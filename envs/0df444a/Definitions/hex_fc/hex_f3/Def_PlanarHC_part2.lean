-- Prove2me | Definitions.hex_fc.hex_f3.Def_PlanarHC_part2
-- name    : PlanarHC_part2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T09:03:32.277855+00:00
-- url     : https://prove2.me/theorems/fcf311fc-aa0a-4030-ad57-a80596e932e6
-- title:
--   Planar Hamiltonian cycle reduction, part 2 of 6
-- statement:
--   Part 2 of 6 of a self-contained, sorry-free formalization of the NP-hardness of Hamiltonian Cycle on planar graphs (Garey–Johnson–Tarjan 1976, Plesník 1979). This part contains the closed-form stages of the crossbar construction and the proof that every operation preserves tours, ending with: a padded CNF is satisfiable iff the final XOR-free instance has a tour.
--
--   The parts are compiled separately only to respect the per-file compilation time limit; part 6 proves the statement of `TermCycDich.planar_hamiltonian_np_hard`.
--
--   **Formalization Note** The declaration `PlanarHC_part2` is a marker; the content lives in the namespaces `PlanarHC`, `PlanarHC.PCNF`, `PlanarHC.Comp`, `PlanarHC.Parse`, `PlanarHC.Conv` and `PlanarHC.Final`.
-- source:
--   M. R. Garey, D. S. Johnson, R. E. Tarjan, The planar Hamiltonian circuit problem is NP-complete, SIAM J. Comput. 5(4) (1976) 704-714; J. Plesník, The NP-completeness of the Hamiltonian cycle problem in planar digraphs with degree bound two, Inform. Process. Lett. 8 (1979) 199-201; cited in Bentert-Cavallaro-Wiederrecht, A Dichotomy for Terminal Cyclability, arXiv:2611.06234, p.67.

import Mathlib
import Definitions.hex_04.hex_83.Def_PlanarHC_part1

-- ===== Tower =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PlanarHC
namespace PCNF
variable (F : PCNF)

/-! ### spec lemmas for the helper searches -/

theorem crossesB_iff (q ι : ℕ) : F.crossesB q ι = true ↔ q < F.NN ∧ ι < F.II ∧
    F.chP ι < 4 * F.DD (F.chC ι) ∧ F.bund ι < F.cnt (F.chC ι) q ∧
    (F.chC ι < F.col q ∨ (F.chC ι = F.col q ∧ F.rng ι < 2)) := by
  simp [crossesB]

theorem crosses_bund (q ι : ℕ) (h : F.crossesB q ι = true) : F.bund ι < F.DD (F.chC ι) := by
  rw [crossesB_iff] at h
  have := F.cnt_mono (F.chC ι) (show q ≤ F.NN by omega)
  unfold DD; omega

theorem crosses_owner_lt (q ι : ℕ) (h : F.crossesB q ι = true) : F.owner ι < q := by
  rw [F.owner_lt_iff ι q (F.crosses_bund q ι h)]
  exact ((F.crossesB_iff q ι).1 h).2.2.2.1

theorem crosses_lt (q ι : ℕ) (h : F.crossesB q ι = true) : q < F.NN ∧ ι < F.II := by
  rw [crossesB_iff] at h; exact ⟨h.1, h.2.1⟩

theorem lastX_spec (q ι ι' : ℕ) : F.lastX q ι = some ι' ↔
    ι' < ι ∧ F.crossesB q ι' = true ∧ ∀ x, ι' < x → x < ι → F.crossesB q x = false :=
  maxBelow_spec _ _ _

theorem lastX_none (q ι : ℕ) : F.lastX q ι = none ↔ ∀ x, x < ι → F.crossesB q x = false :=
  maxBelow_none _ _

theorem prevC_spec (q ι q'' : ℕ) : F.prevC q ι = some q'' ↔
    q'' < q ∧ F.crossesB q'' ι = true ∧ ∀ x, q'' < x → x < q → F.crossesB x ι = false :=
  maxBelow_spec _ _ _

theorem prevC_none (q ι : ℕ) : F.prevC q ι = none ↔ ∀ x, x < q → F.crossesB x ι = false :=
  maxBelow_none _ _

theorem lastOcc_spec (c q q'' : ℕ) : F.lastOcc c q = some q'' ↔
    q'' < q ∧ F.col q'' = c ∧ ∀ x, q'' < x → x < q → F.col x ≠ c := by
  unfold lastOcc; rw [maxBelow_spec]; simp

theorem lastOcc_none (c q : ℕ) : F.lastOcc c q = none ↔ ∀ x, x < q → F.col x ≠ c := by
  unfold lastOcc; rw [maxBelow_none]; simp

/-! ### the stages -/

def doneOp (q0 ι0 q ι : ℕ) : Prop := q < q0 ∨ (q = q0 ∧ ι < ι0)

def started (q0 ι0 q : ℕ) : Prop := q < q0 ∨ (q = q0 ∧ (F.lastX q0 ι0).isSome)

/-- the line of clause slot `(j, k)` -/
def slotLine (j k : ℕ) : ℕ := F.NN - 1 - (j * F.M + k)

/-- column of the port oval `(i, o)` -/
def portCol (i o : ℕ) : ℕ := 2 * (F.n - 1 - i) + (if o = 0 then 1 else 0)

def lowIdx (ι : ℕ) : ℕ := if F.down ι then 1 else 0

/-- ladder `(q, κ)` exists at stage `(q0, ι0)` -/
def ladP (q0 ι0 q κ : ℕ) : Prop :=
  (κ = 0 ∧ q < q0 ∧ q < F.NN) ∨ (1 ≤ κ ∧ F.crossesB q (κ - 1) = true ∧ doneOp q0 ι0 q (κ - 1))

/-- arc `x` of ladder `(q, κ)` has been consumed by later operations -/
def remL (q0 ι0 q κ x : ℕ) : Prop :=
  κ = 0 ∧ ((x = 8 ∧ ∃ q'', q < q'' ∧ q'' < q0 ∧ F.col q'' = F.col q) ∨
    (10 ≤ x ∧ x < 14 ∧ ∃ q'', F.crossesB q'' (F.rungCh q (x - 10)) = true ∧
      doneOp q0 ι0 q'' (F.rungCh q (x - 10))))

def presV (q0 ι0 : ℕ) : Code → Prop
  | (0, a, b, x) => a ≤ 2 * F.n ∧ b = 0 ∧ x = 0
  | (1, a, b, x) => a ≤ F.NN ∧ b = 0 ∧ x = 0
  | (2, a, b, x) => a < F.J ∧ b < F.M ∧ x = 0
  | (3, a, b, x) => a < F.J ∧ b < F.M ∧ x = 0
  | (4, a, b, x) => a < F.n ∧ b = 0 ∧ x < 8
  | (5, a, b, x) => x < 8 ∧ F.ladP q0 ι0 a b
  | (6, a, b, x) => x = 0 ∧ F.crossesB a b = true ∧ doneOp q0 ι0 a b
  | _ => False

def presE (q0 ι0 : ℕ) : Code → Prop
  | (0, a, b, x) => a < F.n ∧ b < 2 ∧ x = 0 ∧ ∀ q', q' < q0 → q' < F.NN → F.col q' ≠ F.portCol a b
  | (1, a, b, x) => a < 2 ∧ b = 0 ∧ x = 0
  | (2, a, b, x) => a < F.J ∧ b < F.M ∧ x < 4 ∧ (x ≠ 0 ∨ ¬ F.started q0 ι0 (F.slotLine a b))
  | (3, a, b, x) => a < F.J ∧ b < F.M ∧ x < 2
  | (4, a, b, x) => a < F.n ∧ b = 0 ∧ x < 14
  | (5, a, b, x) => x < 14 ∧ F.ladP q0 ι0 a b ∧ ¬ F.remL q0 ι0 a b x
  | (6, a, b, x) => F.crossesB a b = true ∧ doneOp q0 ι0 a b ∧
      ((x = F.lowIdx b ∧ ¬ ∃ q'', a < q'' ∧ F.crossesB q'' b = true ∧ doneOp q0 ι0 q'' b) ∨
       (x = 2 ∧ a = q0 ∧ F.lastX q0 ι0 = some b))
  | _ => False

def presX (q0 ι0 : ℕ) (pr : Code × Code) : Prop :=
  (q0 < F.NN ∧ pr = (F.headAt q0 ι0, F.tgtAt q0 q0)) ∨
  (∃ q', q0 < q' ∧ q' < F.NN ∧ pr = (F.slotArc q', F.tgtAt q' q0))


/-! ### basic facts -/

theorem rng_lt (ι : ℕ) : F.rng ι < 4 := by unfold rng; split_ifs <;> omega

theorem ladTlN_some {x y : ℕ} (h : ladTlN x = some y) : y < 8 := by
  unfold ladTlN at h; split_ifs at h with hx
  · obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact z.isLt
theorem ladHdN_some {x y : ℕ} (h : ladHdN x = some y) : y < 8 := by
  unfold ladHdN at h; split_ifs at h with hx
  · obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact z.isLt
theorem ladTlN_none {x : ℕ} (hx : x < 14) (h : ladTlN x = none) : x = 0 ∨ x = 2 := by
  unfold ladTlN at h; rw [dif_pos hx] at h
  have := Inst.ext_tl_facts ⟨x, hx⟩ (Option.map_eq_none_iff.1 h)
  rcases this with h1 | h1 <;> simp [Fin.ext_iff] at h1 <;> omega
theorem ladHdN_none {x : ℕ} (hx : x < 14) (h : ladHdN x = none) : x = 1 ∨ x = 3 := by
  unfold ladHdN at h; rw [dif_pos hx] at h
  have := Inst.ext_hd_facts ⟨x, hx⟩ (Option.map_eq_none_iff.1 h)
  rcases this with h1 | h1 <;> simp [Fin.ext_iff] at h1 <;> omega

@[simp] theorem presV_vVC (q0 ι0 t : ℕ) : F.presV q0 ι0 (vVC t) ↔ t ≤ 2 * F.n := by simp [presV, vVC]
@[simp] theorem presV_vSV (q0 ι0 p : ℕ) : F.presV q0 ι0 (vSV p) ↔ p ≤ F.NN := by simp [presV, vSV]
@[simp] theorem presV_vDV (q0 ι0 j k : ℕ) : F.presV q0 ι0 (vDV j k) ↔ j < F.J ∧ k < F.M := by
  simp [presV, vDV]
@[simp] theorem presV_vEV (q0 ι0 j k : ℕ) : F.presV q0 ι0 (vEV j k) ↔ j < F.J ∧ k < F.M := by
  simp [presV, vEV]
@[simp] theorem presV_vP (q0 ι0 i x : ℕ) : F.presV q0 ι0 (vP i x) ↔ i < F.n ∧ x < 8 := by
  simp [presV, vP]
@[simp] theorem presV_vL (q0 ι0 q κ x : ℕ) : F.presV q0 ι0 (vL q κ x) ↔ x < 8 ∧ F.ladP q0 ι0 q κ := by
  simp [presV, vL]
@[simp] theorem presV_vR (q0 ι0 q ι : ℕ) :
    F.presV q0 ι0 (vR q ι) ↔ F.crossesB q ι = true ∧ doneOp q0 ι0 q ι := by
  simp [presV, vR]

theorem above_pres (q0 ι0 q ι : ℕ) (h : F.crossesB q ι = true) (hq : q ≤ q0) :
    F.presV q0 ι0 (F.above q ι) := by
  unfold above
  rcases hp : F.prevC q ι with _ | q''
  · simp only [presV_vL]
    refine ⟨by have := F.rng_lt ι; omega, Or.inl ⟨rfl, by have := F.crosses_owner_lt q ι h; omega,
      by have := F.crosses_owner_lt q ι h; have := (F.crosses_lt q ι h).1; omega⟩⟩
  · obtain ⟨h1, h2, -⟩ := (F.prevC_spec q ι q'').1 hp
    simp only [presV_vR]; exact ⟨h2, Or.inl (by omega)⟩

theorem botV_pres (q0 ι0 q ι : ℕ) (h : F.crossesB q ι = true) (hq : q ≤ q0) :
    F.presV q0 ι0 (F.botV ι) := by
  unfold botV; simp only [presV_vL]
  refine ⟨by have := F.rng_lt ι; omega, Or.inl ⟨rfl, by have := F.crosses_owner_lt q ι h; omega,
    by have := F.crosses_owner_lt q ι h; have := (F.crosses_lt q ι h).1; omega⟩⟩

theorem slotLine_spos (q : ℕ) (hq : q < F.NN) : F.slotLine (F.spos q / F.M) (F.spos q % F.M) = q := by
  unfold slotLine spos; rw [Nat.div_add_mod']; unfold NN at *; omega

/-- endpoints of an R arc of a done crossing -/
theorem R_ends_pres (q0 ι0 q ι t : ℕ) (h : F.crossesB q ι = true) (hd : doneOp q0 ι0 q ι) :
    F.presV q0 ι0 (F.tl0 (eR q ι t)) ∧ F.presV q0 ι0 (F.hd0 (eR q ι t)) := by
  have hq : q ≤ q0 := by unfold doneOp at hd; omega
  have hR : F.presV q0 ι0 (vR q ι) := (F.presV_vR q0 ι0 q ι).2 ⟨h, hd⟩
  have hA := F.above_pres q0 ι0 q ι h hq
  have hB := F.botV_pres q0 ι0 q ι h hq
  simp only [tl0, hd0, eR]
  split_ifs <;> exact ⟨by assumption, by assumption⟩

/-- endpoints of the head arc -/
theorem headAt_ends_pres (q0 ι0 q ι : ℕ) (hq : q < F.NN) (hι : ι ≤ F.II)
    (hd : q < q0 ∨ (q = q0 ∧ ι ≤ ι0)) :
    F.presV q0 ι0 (F.tl0 (F.headAt q ι)) ∧ F.presV q0 ι0 (F.hd0 (F.headAt q ι)) := by
  unfold headAt
  rcases hx : F.lastX q ι with _ | ι'
  · simp only [slotArc, eSlot, tl0, hd0]
    rw [Nat.div_add_mod']
    simp only [show (0:ℕ) ≠ 3 by omega, show (0:ℕ) ≠ 2 by omega, if_false, presV_vSV]
    unfold spos; omega
  · obtain ⟨h1, h2, -⟩ := (F.lastX_spec q ι ι').1 hx
    exact F.R_ends_pres q0 ι0 q ι' 2 h2 (by unfold doneOp; omega)

theorem portC_ends_pres (q0 ι0 q : ℕ) (hq : q < F.NN) :
    F.presV q0 ι0 (F.tl0 (F.portC q)) ∧ F.presV q0 ι0 (F.hd0 (F.portC q)) := by
  have := F.litN_lt q hq
  simp only [portC, eOval, tl0, hd0, presV_vVC]
  split_ifs <;> omega

theorem tgtAt_ends_pres (q0 ι0 q' q : ℕ) (hq' : q' < F.NN) (hq : q ≤ q0) (hqN : q ≤ F.NN) :
    F.presV q0 ι0 (F.tl0 (F.tgtAt q' q)) ∧ F.presV q0 ι0 (F.hd0 (F.tgtAt q' q)) := by
  unfold tgtAt
  rcases hx : F.lastOcc (F.col q') q with _ | q''
  · exact F.portC_ends_pres q0 ι0 q' hq'
  · obtain ⟨h1, h2, -⟩ := (F.lastOcc_spec _ _ _).1 hx
    have hl : F.ladP q0 ι0 q'' 0 := Or.inl ⟨rfl, by omega, by omega⟩
    simp only [eL, tl0, hd0, show ladTlN 8 = some 6 by decide, show ladHdN 8 = some 5 by decide,
      presV_vL]
    exact ⟨⟨by omega, hl⟩, ⟨by omega, hl⟩⟩

theorem ladP_lt (q0 ι0 q κ : ℕ) (h : F.ladP q0 ι0 q κ) : q < F.NN ∧ q ≤ q0 := by
  rcases h with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · exact ⟨h2, by omega⟩
  · exact ⟨(F.crosses_lt _ _ h1).1, by unfold doneOp at h2; omega⟩

theorem Aarc_ends_pres (q0 ι0 q κ : ℕ) (h : F.ladP q0 ι0 q κ) :
    F.presV q0 ι0 (F.tl0 (F.Aarc q κ)) ∧ F.presV q0 ι0 (F.hd0 (F.Aarc q κ)) := by
  obtain ⟨hq, -⟩ := F.ladP_lt q0 ι0 q κ h
  unfold Aarc kappaIdx
  rcases h with ⟨rfl, h1, -⟩ | ⟨h0, h1, h2⟩
  · rw [if_pos rfl]; exact F.headAt_ends_pres q0 ι0 q _ hq le_rfl (Or.inl h1)
  · rw [if_neg (by omega)]
    have := (F.crosses_lt _ _ h1).2
    exact F.headAt_ends_pres q0 ι0 q _ hq (by omega) (by unfold doneOp at h2; omega)

theorem Barc_ends_pres (q0 ι0 q κ : ℕ) (h : F.ladP q0 ι0 q κ) :
    F.presV q0 ι0 (F.tl0 (F.Barc q κ)) ∧ F.presV q0 ι0 (F.hd0 (F.Barc q κ)) := by
  obtain ⟨hq, hq0⟩ := F.ladP_lt q0 ι0 q κ h
  unfold Barc
  rcases h with ⟨rfl, h1, -⟩ | ⟨h0, h1, h2⟩
  · rw [if_pos rfl]; exact F.tgtAt_ends_pres q0 ι0 q q hq (by omega) (by omega)
  · rw [if_neg (by omega)]
    exact F.R_ends_pres q0 ι0 q (κ - 1) _ h1 h2


theorem wfE (q0 ι0 : ℕ) (e : Code) (h : F.presE q0 ι0 e) :
    F.presV q0 ι0 (F.tlU e) ∧ F.presV q0 ι0 (F.hdU e) := by
  obtain ⟨k, a, b, x⟩ := e
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · simp only [presE] at h
    obtain ⟨ha, hb, rfl, -⟩ := h
    simp only [tlU, hdU, tl0, hd0, presV_vVC]; omega
  · simp only [presE] at h
    obtain ⟨ha, rfl, rfl⟩ := h
    simp only [tlU, hdU, tl0, hd0]
    split_ifs <;> simp
  · simp only [presE] at h
    obtain ⟨ha, hb, hx, -⟩ := h
    have : a * F.M + b < F.NN := by
      unfold NN; have := Nat.mul_le_mul_right F.M (show a + 1 ≤ F.J by omega); rw [Nat.add_mul] at this
      omega
    simp only [tlU, hdU, tl0, hd0]
    split_ifs <;> simp <;> omega
  · simp only [presE] at h
    obtain ⟨ha, hb, hx⟩ := h
    simp only [tlU, hdU, tl0, hd0]
    have := Nat.mod_lt (b + 1) F.hM
    split_ifs <;> simp <;> omega
  · simp only [presE] at h
    obtain ⟨ha, rfl, hx⟩ := h
    simp only [tlU, hdU, tl0, hd0]
    constructor
    · rcases hy : ladTlN x with _ | y
      · simp only; split_ifs <;> simp <;> omega
      · simp only [presV_vP]; exact ⟨ha, ladTlN_some hy⟩
    · rcases hy : ladHdN x with _ | y
      · simp only; split_ifs <;> simp <;> omega
      · simp only [presV_vP]; exact ⟨ha, ladHdN_some hy⟩
  · simp only [presE] at h
    obtain ⟨hx, hl, -⟩ := h
    simp only [tlU, hdU]
    constructor
    · rcases hy : ladTlN x with _ | y
      · simp only; split_ifs
        · exact (F.Aarc_ends_pres q0 ι0 a b hl).1
        · exact (F.Barc_ends_pres q0 ι0 a b hl).1
      · simp only [presV_vL]; exact ⟨ladTlN_some hy, hl⟩
    · rcases hy : ladHdN x with _ | y
      · simp only; split_ifs
        · exact (F.Aarc_ends_pres q0 ι0 a b hl).2
        · exact (F.Barc_ends_pres q0 ι0 a b hl).2
      · simp only [presV_vL]; exact ⟨ladHdN_some hy, hl⟩
  · simp only [presE] at h
    obtain ⟨h1, h2, -⟩ := h
    exact F.R_ends_pres q0 ι0 a b x h1 h2
  · simp [presE] at h

theorem headAt_pres (q0 ι0 : ℕ) (hq : q0 < F.NN) : F.presE q0 ι0 (F.headAt q0 ι0) := by
  unfold headAt
  rcases hx : F.lastX q0 ι0 with _ | ι'
  · simp only [slotArc, eSlot, presE]
    have h1 := F.spos_div_lt q0 hq
    refine ⟨h1, Nat.mod_lt _ F.hM, by omega, Or.inr ?_⟩
    rw [F.slotLine_spos q0 hq]
    unfold started; rw [hx]; simp
  · obtain ⟨h1, h2, -⟩ := (F.lastX_spec q0 ι0 ι').1 hx
    simp only [eR, presE]
    exact ⟨h2, Or.inr ⟨rfl, h1⟩, Or.inr ⟨trivial, trivial, hx⟩⟩

theorem portCol_litN (q : ℕ) :
    F.portCol (F.litN q).2 (if (F.litN q).1 then 0 else 1) = F.col q := by
  unfold portCol col; split_ifs <;> simp_all

theorem tgtAt_pres (q0 ι0 q' : ℕ) (hq' : q' < F.NN) (hq0 : q0 ≤ q') :
    F.presE q0 ι0 (F.tgtAt q' q0) := by
  unfold tgtAt
  rcases hx : F.lastOcc (F.col q') q0 with _ | q''
  · rw [F.lastOcc_none] at hx
    simp only [portC, eOval, presE]
    refine ⟨F.litN_lt q' hq', by split_ifs <;> omega, trivial, fun x h1 h2 => ?_⟩
    rw [F.portCol_litN]; exact hx x h1
  · obtain ⟨h1, h2, h3⟩ := (F.lastOcc_spec _ _ _).1 hx
    simp only [eL, presE]
    refine ⟨by omega, Or.inl ⟨rfl, h1, by omega⟩, ?_⟩
    rintro ⟨-, ⟨-, q3, h4, h5, h6⟩ | ⟨h4, -⟩⟩
    · exact h3 q3 h4 h5 (h6.trans h2)
    · omega

theorem slotArc_pres (q0 ι0 q' : ℕ) (hq' : q' < F.NN) (hq0 : q0 < q') :
    F.presE q0 ι0 (F.slotArc q') := by
  simp only [slotArc, eSlot, presE]
  refine ⟨F.spos_div_lt q' hq', Nat.mod_lt _ F.hM, by omega, Or.inr ?_⟩
  rw [F.slotLine_spos q' hq']
  unfold started; omega

theorem wfX (q0 ι0 : ℕ) (pr : Code × Code) (h : F.presX q0 ι0 pr) :
    F.presE q0 ι0 pr.1 ∧ F.presE q0 ι0 pr.2 := by
  rcases h with ⟨hq, rfl⟩ | ⟨q', h1, h2, rfl⟩
  · exact ⟨F.headAt_pres q0 ι0 hq, F.tgtAt_pres q0 ι0 q0 hq le_rfl⟩
  · exact ⟨F.slotArc_pres q0 ι0 q' h2 h1, F.tgtAt_pres q0 ι0 q' h2 (by omega)⟩


/-- a bound on all name components -/
def Bd : ℕ := F.NN + F.II + 2 * F.n + F.J + F.M + 1

theorem box_finite (B : ℕ) : {v : Code | v.1 < 16 ∧ v.2.1 ≤ B ∧ v.2.2.1 ≤ B ∧ v.2.2.2 < 16}.Finite := by
  have h := (Set.finite_Iio 16).prod ((Set.finite_Iic B).prod ((Set.finite_Iic B).prod (Set.finite_Iio 16)))
  refine h.subset ?_
  rintro ⟨k, a, b, x⟩ ⟨h1, h2, h3, h4⟩
  simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Iic]
  exact ⟨h1, h2, h3, h4⟩

theorem presV_box (q0 ι0 : ℕ) (v : Code) (h : F.presV q0 ι0 v) :
    v.1 < 16 ∧ v.2.1 ≤ F.Bd ∧ v.2.2.1 ≤ F.Bd ∧ v.2.2.2 < 16 := by
  obtain ⟨k, a, b, x⟩ := v
  unfold Bd
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · simp only [presV] at h; simp only; omega
  · simp only [presV] at h; simp only; omega
  · simp only [presV] at h; simp only; omega
  · simp only [presV] at h; simp only; omega
  · simp only [presV] at h; simp only; omega
  · simp only [presV] at h
    obtain ⟨hx, hl⟩ := h
    have := F.ladP_lt q0 ι0 a b hl
    rcases hl with ⟨rfl, -⟩ | ⟨h1, h2, -⟩
    · simp only; omega
    · have := (F.crosses_lt _ _ h2).2; simp only; omega
  · simp only [presV] at h
    obtain ⟨rfl, h1, -⟩ := h
    have := F.crosses_lt _ _ h1; simp only; omega
  · simp [presV] at h

theorem presE_box (q0 ι0 : ℕ) (e : Code) (h : F.presE q0 ι0 e) :
    e.1 < 16 ∧ e.2.1 ≤ F.Bd ∧ e.2.2.1 ≤ F.Bd ∧ e.2.2.2 < 16 := by
  obtain ⟨k, a, b, x⟩ := e
  unfold Bd
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · simp only [presE] at h; simp only; omega
  · simp only [presE] at h; simp only; omega
  · simp only [presE] at h; simp only; omega
  · simp only [presE] at h; simp only; omega
  · simp only [presE] at h; simp only; omega
  · simp only [presE] at h
    obtain ⟨hx, hl, -⟩ := h
    have := F.ladP_lt q0 ι0 a b hl
    rcases hl with ⟨rfl, -⟩ | ⟨h1, h2, -⟩
    · simp only; omega
    · have := (F.crosses_lt _ _ h2).2; simp only; omega
  · simp only [presE] at h
    obtain ⟨h1, -, h3⟩ := h
    have := F.crosses_lt _ _ h1
    have : F.lowIdx b ≤ 1 := by unfold lowIdx; split_ifs <;> omega
    rcases h3 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp only <;> omega
  · simp [presE] at h

/-- the stage after all operations before `(q0, ι0)` -/
def stg (q0 ι0 : ℕ) : Stage F.Om where
  SV := {v | F.presV q0 ι0 v}
  SE := {e | F.presE q0 ι0 e}
  X := {pr | F.presX q0 ι0 pr}
  wfE := fun e he => F.wfE q0 ι0 e he
  wfX := fun pr hpr => F.wfX q0 ι0 pr hpr
  finV := (box_finite F.Bd).subset (fun v hv => F.presV_box q0 ι0 v hv)
  finE := (box_finite F.Bd).subset (fun e he => F.presE_box q0 ι0 e he)


/-! ### the no-op step -/

theorem lastX_succ (q ι : ℕ) : F.lastX q (ι + 1) = if F.crossesB q ι then some ι else F.lastX q ι :=
  maxBelow_succ _ _

theorem doneOp_succ (q0 ι0 q ι : ℕ) : doneOp q0 (ι0 + 1) q ι ↔ doneOp q0 ι0 q ι ∨ (q = q0 ∧ ι = ι0) := by
  unfold doneOp; omega

theorem cd_succ_nc (q0 ι0 q ι : ℕ) (hnc : F.crossesB q0 ι0 = false) :
    (F.crossesB q ι = true ∧ doneOp q0 (ι0 + 1) q ι) ↔ (F.crossesB q ι = true ∧ doneOp q0 ι0 q ι) := by
  rw [doneOp_succ]
  constructor
  · rintro ⟨h1, h2 | ⟨rfl, rfl⟩⟩
    · exact ⟨h1, h2⟩
    · rw [hnc] at h1; exact absurd h1 (by simp)
  · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩

theorem ladP_succ_nc (q0 ι0 q κ : ℕ) (hnc : F.crossesB q0 ι0 = false) :
    F.ladP q0 (ι0 + 1) q κ ↔ F.ladP q0 ι0 q κ := by
  unfold ladP
  have := F.cd_succ_nc q0 ι0 q (κ - 1) hnc
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, this.1 h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, this.2 h2⟩

theorem remL_succ_nc (q0 ι0 q κ x : ℕ) (hnc : F.crossesB q0 ι0 = false) :
    F.remL q0 (ι0 + 1) q κ x ↔ F.remL q0 ι0 q κ x := by
  unfold remL
  constructor
  · rintro ⟨h0, h | ⟨h1, h2, q'', h3⟩⟩
    · exact ⟨h0, Or.inl h⟩
    · exact ⟨h0, Or.inr ⟨h1, h2, q'', (F.cd_succ_nc q0 ι0 _ _ hnc).1 h3⟩⟩
  · rintro ⟨h0, h | ⟨h1, h2, q'', h3⟩⟩
    · exact ⟨h0, Or.inl h⟩
    · exact ⟨h0, Or.inr ⟨h1, h2, q'', (F.cd_succ_nc q0 ι0 _ _ hnc).2 h3⟩⟩

theorem lastX_succ_nc (q0 ι0 : ℕ) (hnc : F.crossesB q0 ι0 = false) :
    F.lastX q0 (ι0 + 1) = F.lastX q0 ι0 := by
  rw [lastX_succ, hnc]; simp

theorem started_succ_nc (q0 ι0 q : ℕ) (hnc : F.crossesB q0 ι0 = false) :
    F.started q0 (ι0 + 1) q ↔ F.started q0 ι0 q := by
  unfold started; rw [F.lastX_succ_nc q0 ι0 hnc]

theorem presV_succ_nc (q0 ι0 : ℕ) (hnc : F.crossesB q0 ι0 = false) (v : Code) :
    F.presV q0 (ι0 + 1) v ↔ F.presV q0 ι0 v := by
  obtain ⟨k, a, b, x⟩ := v
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp only [presV]
  · rw [F.ladP_succ_nc q0 ι0 a b hnc]
  · constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (F.cd_succ_nc q0 ι0 a b hnc).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (F.cd_succ_nc q0 ι0 a b hnc).2 h2⟩

theorem presE_succ_nc (q0 ι0 : ℕ) (hnc : F.crossesB q0 ι0 = false) (e : Code) :
    F.presE q0 (ι0 + 1) e ↔ F.presE q0 ι0 e := by
  obtain ⟨k, a, b, x⟩ := e
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp only [presE]
  · rw [F.started_succ_nc q0 ι0 _ hnc]
  · rw [F.ladP_succ_nc q0 ι0 a b hnc, F.remL_succ_nc q0 ι0 a b x hnc]
  · rw [F.lastX_succ_nc q0 ι0 hnc]
    have e1 := F.cd_succ_nc q0 ι0 a b hnc
    have e2 : ∀ q'', (a < q'' ∧ F.crossesB q'' b = true ∧ doneOp q0 (ι0 + 1) q'' b) ↔
        (a < q'' ∧ F.crossesB q'' b = true ∧ doneOp q0 ι0 q'' b) := by
      intro q''
      have := F.cd_succ_nc q0 ι0 q'' b hnc
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, this.1 h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, this.2 h2⟩
    simp only [exists_congr e2]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(e1.1 ⟨h1, h2.1⟩).1, (e1.1 ⟨h1, h2.1⟩).2, h2.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(e1.2 ⟨h1, h2.1⟩).1, (e1.2 ⟨h1, h2.1⟩).2, h2.2⟩

theorem presX_succ_nc (q0 ι0 : ℕ) (hnc : F.crossesB q0 ι0 = false) (pr : Code × Code) :
    F.presX q0 (ι0 + 1) pr ↔ F.presX q0 ι0 pr := by
  unfold presX headAt; rw [F.lastX_succ_nc q0 ι0 hnc]

theorem step_nc (q0 ι0 : ℕ) (hnc : F.crossesB q0 ι0 = false) :
    (F.stg q0 ι0).inst.HasTour ↔ (F.stg q0 (ι0 + 1)).inst.HasTour :=
  Stage.hasTour_congr _ _ (fun v => (F.presV_succ_nc q0 ι0 hnc v).symm)
    (fun e => (F.presE_succ_nc q0 ι0 hnc e).symm) (fun pr => (F.presX_succ_nc q0 ι0 hnc pr).symm)


/-! ### the crossing step: helpers -/

theorem rungCh_owner_rng (q ι : ℕ) (h : F.crossesB q ι = true) : F.rungCh (F.owner ι) (F.rng ι) = ι := by
  have hb := F.crosses_bund q ι h
  obtain ⟨ho, hc, hcnt⟩ := F.owner_spec ι hb
  have h' := (F.crossesB_iff q ι).1 h
  unfold rungCh; rw [hc, hcnt]
  have key : rpos (F.bund ι) (F.DD (F.chC ι)) (F.rng ι) = F.chP ι := by
    unfold rpos bund rng; split_ifs <;> omega
  rw [key]; unfold chC chP; exact Nat.div_add_mod' ι F.WW

theorem ch_eq_of (q q' ι ι' : ℕ) (h : F.crossesB q ι = true) (h' : F.crossesB q' ι' = true)
    (ho : F.owner ι = F.owner ι') (hr : F.rng ι = F.rng ι') : ι = ι' := by
  rw [← F.rungCh_owner_rng q ι h, ← F.rungCh_owner_rng q' ι' h', ho, hr]

/-- the current lower piece of channel `ι` before line `q` crosses it -/
def curLow (q ι : ℕ) : Code :=
  match F.prevC q ι with
  | some q'' => eR q'' ι (F.lowIdx ι)
  | none => eL (F.owner ι) 0 (10 + F.rng ι)

theorem ladTlN_rung (r : ℕ) (hr : r < 4) : ladTlN (10 + r) = some (if r % 2 = 0 then r else 4 + r) := by
  interval_cases r <;> decide
theorem ladHdN_rung (r : ℕ) (hr : r < 4) : ladHdN (10 + r) = some (if r % 2 = 0 then 4 + r else r) := by
  interval_cases r <;> decide

theorem down_iff (ι : ℕ) : F.down ι = true ↔ F.rng ι % 2 = 0 := by simp [down]

theorem tl_curLow (q ι : ℕ) : F.tlU (F.curLow q ι) = if F.down ι then F.above q ι else F.botV ι := by
  unfold curLow above
  rcases hp : F.prevC q ι with _ | q''
  · simp only [eL, tlU, ladTlN_rung _ (F.rng_lt ι), botV, vL]
    by_cases hd : F.down ι = true
    · rw [if_pos ((F.down_iff ι).1 hd), if_pos hd]
    · rw [if_neg (by rwa [← F.down_iff]), if_neg hd]
  · simp only [eR, tlU, tl0, lowIdx, vR]
    by_cases hd : F.down ι = true <;> simp [hd]

theorem hd_curLow (q ι : ℕ) : F.hdU (F.curLow q ι) = if F.down ι then F.botV ι else F.above q ι := by
  unfold curLow above
  rcases hp : F.prevC q ι with _ | q''
  · simp only [eL, hdU, ladHdN_rung _ (F.rng_lt ι), botV, vL]
    by_cases hd : F.down ι = true
    · rw [if_pos ((F.down_iff ι).1 hd), if_pos hd]
    · rw [if_neg (by rwa [← F.down_iff]), if_neg hd]
  · simp only [eR, hdU, hd0, lowIdx, vR]
    by_cases hd : F.down ι = true <;> simp [hd]

theorem curLow_pres (q0 ι0 : ℕ) (hc : F.crossesB q0 ι0 = true) :
    F.presE q0 ι0 (F.curLow q0 ι0) := by
  unfold curLow
  rcases hp : F.prevC q0 ι0 with _ | q''
  · rw [F.prevC_none] at hp
    simp only [eL, presE]
    have hown := F.crosses_owner_lt q0 ι0 hc
    have hq := (F.crosses_lt q0 ι0 hc).1
    refine ⟨by have := F.rng_lt ι0; omega, Or.inl ⟨rfl, hown, by omega⟩, ?_⟩
    rintro ⟨-, ⟨h8, -⟩ | ⟨-, -, q3, h3, h4⟩⟩
    · omega
    · rw [show 10 + F.rng ι0 - 10 = F.rng ι0 by omega, F.rungCh_owner_rng q0 ι0 hc] at h3 h4
      unfold doneOp at h4
      rcases h4 with h4 | ⟨-, h4⟩
      · rw [hp q3 h4] at h3; exact absurd h3 (by simp)
      · omega
  · obtain ⟨h1, h2, h3⟩ := (F.prevC_spec q0 ι0 q'').1 hp
    simp only [eR, presE]
    refine ⟨h2, Or.inl h1, Or.inl ⟨trivial, ?_⟩⟩
    rintro ⟨q3, h4, h5, h6⟩
    unfold doneOp at h6
    rcases h6 with h6 | ⟨-, h6⟩
    · rw [h3 q3 h4 h6] at h5; exact absurd h5 (by simp)
    · omega

theorem above_eq_vR (a b q'' ι : ℕ) (h : F.above a b = vR q'' ι) : b = ι ∧ F.prevC a b = some q'' := by
  unfold above at h
  rcases hp : F.prevC a b with _ | q3
  · rw [hp] at h; simp [vL, vR] at h
  · rw [hp] at h; simp only [vR, Prod.mk.injEq] at h; exact ⟨h.2.2.1, by rw [h.2.1]⟩

theorem above_eq_vL (a b o κ y : ℕ) (h : F.above a b = vL o κ y) :
    F.prevC a b = none ∧ o = F.owner b ∧ κ = 0 ∧ y = F.rng b := by
  unfold above at h
  rcases hp : F.prevC a b with _ | q3
  · rw [hp] at h; simp only [vL, Prod.mk.injEq] at h; exact ⟨rfl, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
  · rw [hp] at h; simp [vL, vR] at h

theorem slotArc_inj (q q' : ℕ) (hq : q < F.NN) (hq' : q' < F.NN) (h : F.slotArc q = F.slotArc q') : q = q' := by
  have e1 := F.slotLine_spos q hq
  have e2 := F.slotLine_spos q' hq'
  simp only [slotArc, eSlot, Prod.mk.injEq] at h
  rw [← e1, ← e2, h.2.1, h.2.2.1]


theorem crosses_le_prevC (q0 ι0 a : ℕ) (ha : F.crossesB a ι0 = true) (hlt : a < q0) :
    ∃ q'', F.prevC q0 ι0 = some q'' ∧ a ≤ q'' := by
  rcases hp : F.prevC q0 ι0 with _ | q''
  · rw [F.prevC_none] at hp; rw [hp a hlt] at ha; exact absurd ha (by simp)
  · obtain ⟨h1, h2, h3⟩ := (F.prevC_spec q0 ι0 q'').1 hp
    refine ⟨q'', rfl, ?_⟩
    by_contra hn; push Not at hn
    rw [h3 a hn hlt] at ha; exact absurd ha (by simp)

theorem ladTlN_rung_inv (x r : ℕ) (hr : r < 4)
    (h : ladTlN x = some (if r % 2 = 0 then r else 4 + r)) : x = 10 + r := by
  have hx : x < 14 := by
    by_contra hx; unfold ladTlN at h; rw [dif_neg hx] at h; exact absurd h (by simp)
  interval_cases x <;> interval_cases r <;> simp_all [ladTlN, Inst.ladTl]

theorem above_kind (a b : ℕ) : (F.above a b).1 = 5 ∨ (F.above a b).1 = 6 := by
  unfold above; rcases F.prevC a b with _ | q <;> simp [vL, vR]

/-- the done crossing of a present ladder or R arc -/
theorem lad_A_done (q0 ι0 a b ι' : ℕ) (hl : F.ladP q0 ι0 a b)
    (hx : F.lastX a (F.kappaIdx b) = some ι') (hι : ι' = ι0) : a < q0 := by
  obtain ⟨h1, -, -⟩ := (F.lastX_spec _ _ _).1 hx
  rcases hl with ⟨rfl, h2, -⟩ | ⟨h0, -, h2⟩
  · exact h2
  · unfold kappaIdx at h1; rw [if_neg (by omega)] at h1
    unfold doneOp at h2; omega

/-- a present arc's tail is one of a few shapes -/
theorem tail_shapes (q0 ι0 : ℕ) (e : Code) (he : F.presE q0 ι0 e) :
    (F.tlU e).1 ≤ 4 ∨
    (∃ y, e.1 = 5 ∧ ladTlN e.2.2.2 = some y ∧ F.tlU e = vL e.2.1 e.2.2.1 y) ∨
    (∃ ι', F.crossesB e.2.1 ι' = true ∧ doneOp q0 ι0 e.2.1 ι' ∧ (e.1 = 5 ∨ e.1 = 6) ∧
      (F.tlU e = F.above e.2.1 ι' ∨ (F.tlU e = vR e.2.1 ι' ∧ (e.1 = 5 → F.down ι' = false) ∧
        (e.1 = 6 → e.2.2.1 = ι' ∧
        (F.down ι' = true ∧ e.2.2.2 = 1 ∨ F.down ι' = false ∧ e.2.2.2 ≠ 0))))) ∨
    (∃ q3, F.tlU e = vL q3 0 6) ∨
    (e.1 = 6 ∧ F.down e.2.2.1 = false ∧ e.2.2.2 = 0 ∧ F.tlU e = F.botV e.2.2.1) := by
  obtain ⟨k, a, b, x⟩ := e
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · left; simp [tlU, tl0, vVC]
  · left; simp only [tlU, tl0]; split_ifs <;> simp [vVC, vSV]
  · left; simp only [tlU, tl0]; split_ifs <;> simp [vEV, vSV]
  · left; simp only [tlU, tl0]; split_ifs <;> simp [vEV, vDV]
  · left; simp only [tlU, tl0]; rcases ladTlN x with _ | y <;> simp only [vP, vVC] <;> (try split_ifs) <;> simp
  · simp only [presE] at he
    obtain ⟨hx14, hl, -⟩ := he
    rcases hy : ladTlN x with _ | y
    · rcases ladTlN_none hx14 hy with rfl | rfl
      · -- head side
        have htl : F.tlU (5, a, b, 0) = F.tl0 (F.Aarc a b) := by simp only [tlU, hy]; rfl
        unfold Aarc headAt at htl
        rcases hxa : F.lastX a (F.kappaIdx b) with _ | ι'
        · rw [hxa] at htl; left; rw [htl]; simp [slotArc, eSlot, tl0, vSV]
        · rw [hxa] at htl
          obtain ⟨h1, hcx, -⟩ := (F.lastX_spec _ _ _).1 hxa
          have hdn : doneOp q0 ι0 a ι' := by
            rcases hl with ⟨rfl, h2, -⟩ | ⟨h0, -, h2⟩
            · exact Or.inl h2
            · unfold kappaIdx at h1; rw [if_neg (by omega)] at h1
              unfold doneOp at h2 ⊢; omega
          right; right; left
          refine ⟨ι', hcx, hdn, Or.inl rfl, ?_⟩
          simp only [eR, tl0] at htl
          by_cases hd' : F.down ι' = true
          · left; rw [htl, if_pos hd', if_neg (by omega)]
          · right; rw [htl, if_neg hd', if_neg (by omega)]
            exact ⟨rfl, fun _ => by simpa using hd', fun h => absurd h (by omega)⟩
      · -- tail side
        have htl : F.tlU (5, a, b, 2) = F.tl0 (F.Barc a b) := by simp only [tlU, hy]; rfl
        unfold Barc at htl
        by_cases hb : b = 0
        · rw [if_pos hb] at htl
          unfold tgtAt at htl
          rcases hlo : F.lastOcc (F.col a) a with _ | q3
          · rw [hlo] at htl; left; rw [htl]; simp [portC, eOval, tl0, vVC]
          · rw [hlo] at htl
            right; right; right; left
            exact ⟨q3, by rw [htl]; simp [eL, tl0, show ladTlN 8 = some 6 by decide]⟩
        · rw [if_neg hb] at htl
          obtain ⟨-, hcb, hdb⟩ : 1 ≤ b ∧ F.crossesB a (b - 1) = true ∧ doneOp q0 ι0 a (b - 1) := by
            rcases hl with ⟨h1, -⟩ | h1
            · exact absurd h1 hb
            · exact h1
          right; right; left
          refine ⟨b - 1, hcb, hdb, Or.inl rfl, ?_⟩
          simp only [eR, tl0] at htl
          by_cases hd' : F.down (b - 1) = true
          · left; rw [htl, if_pos hd', if_pos hd', if_neg (by omega)]
          · right; rw [htl, if_neg hd', if_neg hd', if_neg (by omega)]
            exact ⟨rfl, fun _ => by simpa using hd', fun h => absurd h (by omega)⟩
    · right; left; exact ⟨y, rfl, rfl, by simp only [tlU, hy]⟩
  · simp only [presE] at he
    obtain ⟨hcab, hdab, -⟩ := he
    have htl : F.tlU (6, a, b, x) = F.tl0 (6, a, b, x) := rfl
    simp only [tl0] at htl
    by_cases hdb : F.down b = true
    · rw [if_pos hdb] at htl
      right; right; left
      refine ⟨b, hcab, hdab, Or.inr rfl, ?_⟩
      by_cases hx1 : x = 1
      · right; rw [if_pos hx1] at htl
        exact ⟨htl, fun h => absurd h (by omega), fun _ => ⟨rfl, Or.inl ⟨hdb, hx1⟩⟩⟩
      · left; rw [if_neg hx1] at htl; exact htl
    · rw [if_neg hdb] at htl
      by_cases hx0 : x = 0
      · rw [if_pos hx0] at htl
        right; right; right; right
        exact ⟨rfl, by simpa using hdb, hx0, htl⟩
      · rw [if_neg hx0] at htl
        right; right; left
        exact ⟨b, hcab, hdab, Or.inr rfl, Or.inr ⟨htl, fun h => absurd h (by omega),
          fun _ => ⟨rfl, Or.inr ⟨by simpa using hdb, hx0⟩⟩⟩⟩
  · simp [presE] at he

theorem crossing_contra (q0 ι0 a : ℕ) (ha : F.crossesB a ι0 = true) (hlt : a < q0) :
    ∃ q'', F.prevC q0 ι0 = some q'' ∧ a ≤ q'' := F.crosses_le_prevC q0 ι0 a ha hlt

theorem curLow_forced (q0 ι0 : ℕ) (hc : F.crossesB q0 ι0 = true) (e : Code)
    (he : F.presE q0 ι0 e) (htl : F.tlU e = F.tlU (F.curLow q0 ι0)) : e = F.curLow q0 ι0 := by
  rw [F.tl_curLow] at htl
  have hrng := F.rng_lt ι0
  have hsh := F.tail_shapes q0 ι0 e he
  obtain ⟨k, a, b, x⟩ := e
  simp only at hsh
  -- the three shapes of the target vertex
  by_cases hd : F.down ι0 = true
  · rw [if_pos hd] at htl
    have hev : F.rng ι0 % 2 = 0 := (F.down_iff ι0).1 hd
    rcases hp0 : F.prevC q0 ι0 with _ | q''
    · have hT : F.above q0 ι0 = vL (F.owner ι0) 0 (F.rng ι0) := by unfold above; rw [hp0]
      rw [hT] at htl
      rcases hsh with h | ⟨y, hk, hy, h⟩ | ⟨ι', hcx, hdx, -, h | ⟨h, -⟩⟩ | ⟨q3, h⟩ | ⟨-, -, -, h⟩
      · rw [htl] at h; simp [vL] at h
      · rw [htl] at h; simp only [vL, Prod.mk.injEq] at h
        obtain ⟨-, h1, h2, h3⟩ := h
        subst h1; subst h2; subst h3
        subst hk
        have hx := ladTlN_rung_inv x (F.rng ι0) hrng (by rw [hy, if_pos hev])
        unfold curLow; rw [hp0, hx]; rfl
      · exfalso; rw [htl] at h
        obtain ⟨-, h1, -, h2⟩ := F.above_eq_vL a ι' _ _ _ h.symm
        have hι := F.ch_eq_of a q0 ι' ι0 hcx hc h1.symm h2.symm
        subst hι
        have : a < q0 := by
          rcases hdx with h3 | ⟨rfl, h3⟩
          · exact h3
          · omega
        obtain ⟨q4, h4, -⟩ := F.crossing_contra q0 ι' a hcx this
        rw [hp0] at h4; exact absurd h4 (by simp)
      · exfalso; rw [htl] at h; simp [vL, vR] at h
      · exfalso; rw [htl] at h; simp only [vL, Prod.mk.injEq] at h; omega
      · exfalso; rw [htl] at h; simp only [botV, vL, Prod.mk.injEq] at h; omega
    · have hT : F.above q0 ι0 = vR q'' ι0 := by unfold above; rw [hp0]
      rw [hT] at htl
      obtain ⟨hq'', hcq, hmax⟩ := (F.prevC_spec q0 ι0 q'').1 hp0
      rcases hsh with h | ⟨y, hk, hy, h⟩ | ⟨ι', hcx, hdx, hk56, h | ⟨h, h5, h6⟩⟩ | ⟨q3, h⟩ | ⟨-, -, -, h⟩
      · rw [htl] at h; simp [vR] at h
      · exfalso; rw [htl] at h; simp [vL, vR] at h
      · exfalso; rw [htl] at h
        obtain ⟨rfl, h2⟩ := F.above_eq_vR a ι' _ _ h.symm
        obtain ⟨h3, -, -⟩ := (F.prevC_spec a ι' q'').1 h2
        have : a < q0 := by
          rcases hdx with h4 | ⟨rfl, h4⟩
          · exact h4
          · omega
        rw [hmax a h3 this] at hcx; exact absurd hcx (by simp)
      · rw [htl] at h; simp only [vR, Prod.mk.injEq] at h
        obtain ⟨-, h1, h2, -⟩ := h
        subst h1; subst h2
        rcases hk56 with hk5 | hk6
        · exfalso; have := h5 hk5; rw [hd] at this; exact absurd this (by simp)
        · have hk6' : k = 6 := hk6
          subst hk6'
          obtain ⟨rfl, hx⟩ := h6 rfl
          rcases hx with ⟨-, rfl⟩ | ⟨hf, -⟩
          · unfold curLow; rw [hp0]; simp [lowIdx, hd, eR]
          · rw [hd] at hf; exact absurd hf (by simp)
      · exfalso; rw [htl] at h; simp [vL, vR] at h
      · exfalso; rw [htl] at h; simp [botV, vL, vR] at h
  · rw [if_neg hd] at htl
    have hodd : F.rng ι0 % 2 = 1 := by have := (F.down_iff ι0).not.1 hd; omega
    rcases hsh with h | ⟨y, hk, hy, h⟩ | ⟨ι', hcx, hdx, -, h | ⟨h, -⟩⟩ | ⟨q3, h⟩ | ⟨hk, hdb, hx0, h⟩
    · rw [htl] at h; simp [botV, vL] at h
    · rw [htl] at h; simp only [botV, vL, Prod.mk.injEq] at h
      obtain ⟨-, h1, h2, h3⟩ := h
      subst h1; subst h2; subst h3
      subst hk
      have hx := ladTlN_rung_inv x (F.rng ι0) hrng (by rw [hy, if_neg (by omega)])
      unfold curLow
      rcases hp0 : F.prevC q0 ι0 with _ | q''
      · rw [hx]; rfl
      · exfalso
        obtain ⟨h1, h2, -⟩ := (F.prevC_spec q0 ι0 q'').1 hp0
        simp only [presE] at he
        apply he.2.2
        refine ⟨rfl, Or.inr ⟨by omega, by omega, q'', ?_⟩⟩
        rw [hx, show 10 + F.rng ι0 - 10 = F.rng ι0 by omega, F.rungCh_owner_rng q0 ι0 hc]
        exact ⟨h2, Or.inl h1⟩
    · exfalso; rw [htl] at h
      have hv := h.symm
      unfold above botV at hv
      have := F.rng_lt ι'
      rcases hp : F.prevC a ι' with _ | q3 <;> rw [hp] at hv
      · simp only [vL, Prod.mk.injEq] at hv; omega
      · simp only [vR, vL, Prod.mk.injEq] at hv; exact absurd hv.1 (by decide)
    · exfalso; rw [htl] at h; simp [botV, vL, vR] at h
    · exfalso; rw [htl] at h; simp only [botV, vL, Prod.mk.injEq] at h; omega
    · rw [htl] at h; simp only [botV, vL, Prod.mk.injEq] at h
      subst hk
      simp only [presE] at he
      obtain ⟨hcab, hdab, hcase⟩ := he
      have hι : b = ι0 := F.ch_eq_of a q0 b ι0 hcab hc h.2.1.symm (by have := h.2.2.2; omega)
      subst hι
      have : a < q0 := by
        rcases hdab with h3 | ⟨rfl, h3⟩
        · exact h3
        · omega
      obtain ⟨q4, h4, h5⟩ := F.crossing_contra q0 b a hcab this
      have hlow : F.lowIdx b = 0 := by unfold lowIdx; rw [if_neg hd]
      rcases hcase with ⟨-, hno⟩ | ⟨hx2, -⟩
      · have : a = q4 := by
          by_contra hne
          obtain ⟨h6, h7, -⟩ := (F.prevC_spec q0 b q4).1 h4
          exact hno ⟨q4, by omega, h7, Or.inl h6⟩
        subst this
        unfold curLow; rw [h4, hlow, hx0]; rfl
      · omega


/-! ### the crossing step: set characterizations -/

theorem cd_succ_c (q0 ι0 q ι : ℕ) (hc : F.crossesB q0 ι0 = true) :
    (F.crossesB q ι = true ∧ doneOp q0 (ι0 + 1) q ι) ↔
      (F.crossesB q ι = true ∧ doneOp q0 ι0 q ι) ∨ (q = q0 ∧ ι = ι0) := by
  rw [doneOp_succ]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h2
  · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨hc, Or.inr ⟨rfl, rfl⟩⟩

theorem ladP_succ_c (q0 ι0 q κ : ℕ) (hc : F.crossesB q0 ι0 = true) :
    F.ladP q0 (ι0 + 1) q κ ↔ F.ladP q0 ι0 q κ ∨ (q = q0 ∧ κ = ι0 + 1) := by
  unfold ladP
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · rcases (F.cd_succ_c q0 ι0 q (κ - 1) hc).1 h2 with h3 | ⟨h3, h4⟩
      · exact Or.inl (Or.inr ⟨h1, h3⟩)
      · exact Or.inr ⟨h3, by omega⟩
  · rintro ((h | ⟨h1, h2⟩) | ⟨hq, hκ⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, (F.cd_succ_c q0 ι0 q (κ - 1) hc).2 (Or.inl h2)⟩
    · rw [hq, hκ]
      exact Or.inr ⟨by omega, (F.cd_succ_c q0 ι0 q0 (ι0 + 1 - 1) hc).2 (Or.inr ⟨rfl, by omega⟩)⟩

theorem lastX_succ_c (q0 ι0 : ℕ) (hc : F.crossesB q0 ι0 = true) : F.lastX q0 (ι0 + 1) = some ι0 := by
  rw [lastX_succ, hc]; rfl

theorem tlU_ne5 (e : Code) (h : e.1 ≠ 5) : F.tlU e = F.tl0 e := by
  obtain ⟨k, a, b, x⟩ := e
  simp only at h
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp_all [tlU]

theorem hdU_ne5 (e : Code) (h : e.1 ≠ 5) : F.hdU e = F.hd0 e := by
  obtain ⟨k, a, b, x⟩ := e
  simp only at h
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp_all [hdU]

theorem headAt_kind (q ι : ℕ) : (F.headAt q ι).1 = 2 ∧ (F.headAt q ι).2.2.2 = 0 ∨
    (F.headAt q ι).1 = 6 ∧ (F.headAt q ι).2.2.2 = 2 := by
  unfold headAt; rcases F.lastX q ι with _ | ι' <;> simp [slotArc, eSlot, eR]

theorem tgtAt_kind (q q0 : ℕ) : (F.tgtAt q q0).1 = 0 ∨ (F.tgtAt q q0).1 = 5 ∧ (F.tgtAt q q0).2.2.2 = 8 := by
  unfold tgtAt; rcases F.lastOcc (F.col q) q0 with _ | q'' <;> simp [portC, eOval, eL]

theorem curLow_kind (q ι : ℕ) : (F.curLow q ι).1 = 6 ∧ (F.curLow q ι).2.2.2 ≤ 1 ∨
    (F.curLow q ι).1 = 5 ∧ 10 ≤ (F.curLow q ι).2.2.2 := by
  unfold curLow lowIdx; rcases F.prevC q ι with _ | q'' <;> simp [eL, eR]
  split_ifs <;> omega

theorem slotArc_of_line (a b : ℕ) (ha : a < F.J) (hb : b < F.M) :
    F.slotArc (F.slotLine a b) = (2, a, b, 0) := by
  have h1 : a * F.M + b < F.NN := by
    unfold NN; have := Nat.mul_le_mul_right F.M (show a + 1 ≤ F.J by omega); rw [Nat.add_mul] at this
    omega
  have h2 : F.spos (F.slotLine a b) = a * F.M + b := by unfold spos slotLine; omega
  simp only [slotArc, eSlot, h2]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ F.hM, Nat.div_eq_of_lt hb, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]


theorem curLow_eq_R (q0 ι0 a b x : ℕ) (hc : F.crossesB q0 ι0 = true)
    (hcab : F.crossesB a b = true) (hdab : doneOp q0 ι0 a b)
    (hlow : x = F.lowIdx b ∧ ¬ ∃ q'', a < q'' ∧ F.crossesB q'' b = true ∧ doneOp q0 ι0 q'' b) :
    (6, a, b, x) = F.curLow q0 ι0 ↔ (b = ι0 ∧ a < q0) := by
  constructor
  · intro h
    unfold curLow at h
    rcases hp : F.prevC q0 ι0 with _ | q'' <;> rw [hp] at h
    · simp [eL] at h
    · simp only [eR, Prod.mk.injEq] at h
      obtain ⟨-, h1, h2, -⟩ := h
      refine ⟨h2, ?_⟩
      rw [h1]; exact ((F.prevC_spec q0 ι0 q'').1 hp).1
  · rintro ⟨rfl, ha⟩
    obtain ⟨q4, h4, h5⟩ := F.crossing_contra q0 b a hcab ha
    have : a = q4 := by
      by_contra hne
      obtain ⟨h6, h7, -⟩ := (F.prevC_spec q0 b q4).1 h4
      exact hlow.2 ⟨q4, by omega, h7, Or.inl h6⟩
    subst this
    unfold curLow; rw [h4, hlow.1]; rfl

theorem curLow_eq_L (q0 ι0 a b x : ℕ) (hc : F.crossesB q0 ι0 = true)
    (hpres : F.presE q0 ι0 (5, a, b, x)) :
    (5, a, b, x) = F.curLow q0 ι0 ↔ (b = 0 ∧ 10 ≤ x ∧ x < 14 ∧ F.rungCh a (x - 10) = ι0) := by
  simp only [presE] at hpres
  obtain ⟨hx14, hl, hrem⟩ := hpres
  constructor
  · intro h
    unfold curLow at h
    rcases hp : F.prevC q0 ι0 with _ | q'' <;> rw [hp] at h
    · simp only [eL, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl, rfl⟩ := h
      refine ⟨rfl, by omega, by have := F.rng_lt ι0; omega, ?_⟩
      rw [show 10 + F.rng ι0 - 10 = F.rng ι0 by omega]
      exact F.rungCh_owner_rng q0 ι0 hc
    · simp [eR] at h
  · rintro ⟨rfl, h10, h14, hr⟩
    have ha : a < F.NN := (F.ladP_lt q0 ι0 a 0 hl).1
    have ho := F.rungCh_owner a (x - 10) ha (by omega)
    have hrr := F.rungCh_rng a (x - 10) ha (by omega)
    rw [hr] at ho hrr
    unfold curLow
    rcases hp : F.prevC q0 ι0 with _ | q''
    · rw [ho, hrr, show 10 + (x - 10) = x by omega]; rfl
    · exfalso
      obtain ⟨h1, h2, -⟩ := (F.prevC_spec q0 ι0 q'').1 hp
      apply hrem
      exact ⟨rfl, Or.inr ⟨h10, h14, q'', by rw [hr]; exact h2, by rw [hr]; exact Or.inl h1⟩⟩

theorem presV_succ_c (q0 ι0 : ℕ) (hc : F.crossesB q0 ι0 = true) (v : Code) :
    F.presV q0 (ι0 + 1) v ↔ F.presV q0 ι0 v ∨ v = vR q0 ι0 ∨ ∃ i : Fin 8, vL q0 (ι0 + 1) i = v := by
  obtain ⟨k, a, b, x⟩ := v
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · simp [presV, vR, vL]
  · simp [presV, vR, vL]
  · simp [presV, vR, vL]
  · simp [presV, vR, vL]
  · simp [presV, vR, vL]
  · simp only [presV, vR, vL, Prod.mk.injEq]
    rw [F.ladP_succ_c q0 ι0 a b hc]
    constructor
    · rintro ⟨hx, h | ⟨h1, h2⟩⟩
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (Or.inr ⟨⟨x, hx⟩, by simp [h1, h2]⟩)
    · rintro (⟨hx, h⟩ | h | ⟨i, h⟩)
      · exact ⟨hx, Or.inl h⟩
      · exact absurd h.1 (by decide)
      · simp only [true_and] at h
        obtain ⟨h1, h2, h3⟩ := h
        rw [← h3]; exact ⟨i.isLt, Or.inr ⟨h1.symm, h2.symm⟩⟩
  · simp only [presV, vR, vL, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, h⟩
      rcases (F.cd_succ_c q0 ι0 a b hc).1 h with h | ⟨h1, h2⟩
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (Or.inl ⟨trivial, h1, h2, hx⟩)
    · rintro (⟨hx, h⟩ | ⟨-, h1, h2, hx⟩ | ⟨i, h⟩)
      · exact ⟨hx, (F.cd_succ_c q0 ι0 a b hc).2 (Or.inl h)⟩
      · exact ⟨hx, (F.cd_succ_c q0 ι0 a b hc).2 (Or.inr ⟨h1, h2⟩)⟩
      · exact absurd h.1 (by decide)
  · simp [presV, vR, vL]


theorem remL_succ_c (q0 ι0 q κ x : ℕ) (hc : F.crossesB q0 ι0 = true) :
    F.remL q0 (ι0 + 1) q κ x ↔
      F.remL q0 ι0 q κ x ∨ (κ = 0 ∧ 10 ≤ x ∧ x < 14 ∧ F.rungCh q (x - 10) = ι0) := by
  unfold remL
  constructor
  · rintro ⟨h0, h | ⟨h1, h2, q'', h3⟩⟩
    · exact Or.inl ⟨h0, Or.inl h⟩
    · rcases (F.cd_succ_c q0 ι0 q'' _ hc).1 h3 with h4 | ⟨-, h4⟩
      · exact Or.inl ⟨h0, Or.inr ⟨h1, h2, q'', h4⟩⟩
      · exact Or.inr ⟨h0, h1, h2, h4⟩
  · rintro (⟨h0, h | ⟨h1, h2, q'', h3⟩⟩ | ⟨h0, h1, h2, h3⟩)
    · exact ⟨h0, Or.inl h⟩
    · exact ⟨h0, Or.inr ⟨h1, h2, q'', (F.cd_succ_c q0 ι0 q'' _ hc).2 (Or.inl h3)⟩⟩
    · exact ⟨h0, Or.inr ⟨h1, h2, q0, (F.cd_succ_c q0 ι0 q0 _ hc).2 (Or.inr ⟨rfl, h3⟩)⟩⟩

theorem presE_succ_c (q0 ι0 : ℕ) (hc : F.crossesB q0 ι0 = true) (e : Code) :
    F.presE q0 (ι0 + 1) e ↔ (F.presE q0 ι0 e ∧ e ≠ F.curLow q0 ι0 ∧ e ≠ F.headAt q0 ι0) ∨
      e = (if F.down ι0 then eR q0 ι0 1 else eR q0 ι0 0) ∨ e = eR q0 ι0 2 ∨
      ∃ k : Fin 14, eL q0 (ι0 + 1) k = e := by
  have hq0 := (F.crosses_lt q0 ι0 hc).1
  have hcl := F.curLow_kind q0 ι0
  have hhk := F.headAt_kind q0 ι0
  have hnew : ∀ e : Code, e.1 ≠ 5 → e.1 ≠ 6 →
      ¬ (e = (if F.down ι0 then eR q0 ι0 1 else eR q0 ι0 0) ∨ e = eR q0 ι0 2 ∨
        ∃ k : Fin 14, eL q0 (ι0 + 1) k = e) := by
    rintro e h5 h6 (h | h | ⟨k, h⟩)
    · split_ifs at h <;> rw [h] at h6 <;> exact h6 rfl
    · rw [h] at h6; exact h6 rfl
    · rw [← h] at h5; exact h5 rfl
  obtain ⟨k, a, b, x⟩ := e
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · have h1 : (0, a, b, x) ≠ F.curLow q0 ι0 := fun h => by rw [← h] at hcl; simp at hcl
    have h2 : (0, a, b, x) ≠ F.headAt q0 ι0 := fun h => by rw [← h] at hhk; simp at hhk
    have h3 := hnew (0, a, b, x) (by simp) (by simp)
    constructor
    · intro h; exact Or.inl ⟨h, h1, h2⟩
    · rintro (⟨h, -, -⟩ | h)
      · exact h
      · exact absurd h h3
  · have h1 : (1, a, b, x) ≠ F.curLow q0 ι0 := fun h => by rw [← h] at hcl; simp at hcl
    have h2 : (1, a, b, x) ≠ F.headAt q0 ι0 := fun h => by rw [← h] at hhk; simp at hhk
    have h3 := hnew (1, a, b, x) (by simp) (by simp)
    constructor
    · intro h; exact Or.inl ⟨h, h1, h2⟩
    · rintro (⟨h, -, -⟩ | h)
      · exact h
      · exact absurd h h3
  · -- slot arcs
    have h1 : (2, a, b, x) ≠ F.curLow q0 ι0 := fun h => by rw [← h] at hcl; simp at hcl
    have h3 := hnew (2, a, b, x) (by simp) (by simp)
    have hst : ∀ q, F.started q0 (ι0 + 1) q ↔ q < q0 ∨ q = q0 := by
      intro q; unfold started; rw [F.lastX_succ_c q0 ι0 hc]; simp
    simp only [presE, hst]
    constructor
    · rintro ⟨ha, hb, hx, h⟩
      left
      refine ⟨⟨ha, hb, hx, ?_⟩, h1, ?_⟩
      · rcases h with h | h
        · exact Or.inl h
        · right; unfold started; omega
      · intro he
        rcases h with h | h
        · rcases hhk with ⟨-, h4⟩ | ⟨h4, -⟩ <;> rw [← he] at h4 <;> simp at h4 <;> omega
        · have e2 := F.slotArc_of_line a b ha hb
          unfold headAt at he
          rcases hx' : F.lastX q0 ι0 with _ | ι'
          · rw [hx'] at he
            have hx0 : x = 0 := by
              have := congrArg (fun z : Code => z.2.2.2) he; simp [slotArc, eSlot] at this; exact this
            subst hx0
            have : F.slotLine a b = q0 := by
              apply F.slotArc_inj _ _ (by unfold slotLine NN at *; omega) hq0
              rw [e2, he]
            omega
          · rw [hx'] at he; simp [eR] at he
    · rintro (⟨⟨ha, hb, hx, h⟩, -, h2⟩ | h)
      · refine ⟨ha, hb, hx, ?_⟩
        rcases h with h | h
        · exact Or.inl h
        · by_cases hx0 : x = 0
          · subst hx0
            right
            unfold started at h
            push Not at h
            obtain ⟨h4, h5⟩ := h
            rintro (h6 | h6)
            · exact absurd h6 (by omega)
            · apply h2
              have h7 := h5 h6
              unfold headAt
              rcases hx' : F.lastX q0 ι0 with _ | ι'
              · rw [← h6, F.slotArc_of_line a b ha hb]
              · rw [hx'] at h7; simp at h7
          · exact Or.inl hx0
      · exact absurd h h3
  · have h1 : (3, a, b, x) ≠ F.curLow q0 ι0 := fun h => by rw [← h] at hcl; simp at hcl
    have h2 : (3, a, b, x) ≠ F.headAt q0 ι0 := fun h => by rw [← h] at hhk; simp at hhk
    have h3 := hnew (3, a, b, x) (by simp) (by simp)
    constructor
    · intro h; exact Or.inl ⟨h, h1, h2⟩
    · rintro (⟨h, -, -⟩ | h)
      · exact h
      · exact absurd h h3
  · have h1 : (4, a, b, x) ≠ F.curLow q0 ι0 := fun h => by rw [← h] at hcl; simp at hcl
    have h2 : (4, a, b, x) ≠ F.headAt q0 ι0 := fun h => by rw [← h] at hhk; simp at hhk
    have h3 := hnew (4, a, b, x) (by simp) (by simp)
    constructor
    · intro h; exact Or.inl ⟨h, h1, h2⟩
    · rintro (⟨h, -, -⟩ | h)
      · exact h
      · exact absurd h h3
  · -- ladder arcs
    have h2 : (5, a, b, x) ≠ F.headAt q0 ι0 := fun h => by rw [← h] at hhk; simp at hhk
    by_cases hab : a = q0 ∧ b = ι0 + 1
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [presE]
      rw [F.ladP_succ_c a ι0 a (ι0 + 1) hc, F.remL_succ_c a ι0 a (ι0 + 1) x hc]
      have hnl : ¬ F.ladP a ι0 a (ι0 + 1) := by
        unfold ladP doneOp; omega
      constructor
      · rintro ⟨hx, -, -⟩
        exact Or.inr (Or.inr (Or.inr ⟨⟨x, hx⟩, rfl⟩))
      · rintro (⟨⟨-, hl, -⟩, -⟩ | h | h | ⟨k, hk⟩)
        · exact absurd hl hnl
        · split_ifs at h <;> simp [eR] at h
        · simp [eR] at h
        · simp only [eL, Prod.mk.injEq] at hk
          refine ⟨by rw [← hk.2.2.2]; exact k.isLt, Or.inr ⟨rfl, rfl⟩, ?_⟩
          rintro (⟨⟨h0, -⟩⟩ | ⟨h0, -⟩) <;> omega
    · have hnew' : ¬ ((5, a, b, x) = (if F.down ι0 then eR q0 ι0 1 else eR q0 ι0 0) ∨
          (5, a, b, x) = eR q0 ι0 2 ∨ ∃ k : Fin 14, eL q0 (ι0 + 1) k = (5, a, b, x)) := by
        rintro (h | h | ⟨k, hk⟩)
        · split_ifs at h <;> simp [eR] at h
        · simp [eR] at h
        · simp only [eL, Prod.mk.injEq] at hk; exact hab ⟨hk.2.1.symm, hk.2.2.1.symm⟩
      have hl' : ∀ h0 : F.presE q0 ι0 (5, a, b, x),
          ((5, a, b, x) = F.curLow q0 ι0 ↔ (b = 0 ∧ 10 ≤ x ∧ x < 14 ∧ F.rungCh a (x - 10) = ι0)) :=
        fun h0 => F.curLow_eq_L q0 ι0 a b x hc h0
      constructor
      · intro h
        left
        simp only [presE] at h
        obtain ⟨hx, hl, hr⟩ := h
        rw [F.ladP_succ_c q0 ι0 a b hc] at hl
        rw [F.remL_succ_c q0 ι0 a b x hc] at hr
        push Not at hr
        rcases hl with hl | hl
        · have h0 : F.presE q0 ι0 (5, a, b, x) := ⟨hx, hl, hr.1⟩
          refine ⟨h0, fun he => ?_, h2⟩
          have := (hl' h0).1 he
          exact absurd this.2.2.2 (hr.2 this.1 this.2.1 this.2.2.1)
        · exact absurd hl hab
      · rintro (⟨h0, hne, -⟩ | h)
        · have h0' := h0
          simp only [presE] at h0' ⊢
          obtain ⟨hx, hl, hr⟩ := h0'
          refine ⟨hx, (F.ladP_succ_c q0 ι0 a b hc).2 (Or.inl hl), ?_⟩
          rw [F.remL_succ_c q0 ι0 a b x hc]
          rintro (h | h)
          · exact hr h
          · exact hne ((hl' h0).2 h)
        · exact absurd h hnew'
  · -- R arcs
    have hnL : ¬ ∃ k : Fin 14, eL q0 (ι0 + 1) k = (6, a, b, x) := by
      rintro ⟨k, hk⟩; simp [eL] at hk
    have hdbl : F.lastX q0 (ι0 + 1) = some ι0 := F.lastX_succ_c q0 ι0 hc
    by_cases hab : a = q0 ∧ b = ι0
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [presE, hdbl]
      have hnd : ¬ doneOp a b a b := by unfold doneOp; omega
      constructor
      · rintro ⟨-, -, ⟨hx, -⟩ | ⟨hx, -, -⟩⟩
        · right; left; unfold lowIdx at hx; subst hx; split_ifs <;> rfl
        · right; right; left; subst hx; rfl
      · rintro (⟨⟨-, hd, -⟩, -⟩ | h | h | h)
        · exact absurd hd hnd
        · refine ⟨hc, Or.inr ⟨rfl, by omega⟩, Or.inl ⟨?_, ?_⟩⟩
          · unfold lowIdx; split_ifs at h <;> simp [eR] at h <;> simp [*]
          · rintro ⟨q'', h1, -, h3⟩; unfold doneOp at h3; omega
        · refine ⟨hc, Or.inr ⟨rfl, by omega⟩, Or.inr ⟨?_, trivial, trivial⟩⟩
          simp [eR] at h; exact h
        · exact absurd h hnL
    · have hnew' : ¬ ((6, a, b, x) = (if F.down ι0 then eR q0 ι0 1 else eR q0 ι0 0) ∨
          (6, a, b, x) = eR q0 ι0 2 ∨ ∃ k : Fin 14, eL q0 (ι0 + 1) k = (6, a, b, x)) := by
        rintro (h | h | h)
        · split_ifs at h <;> simp only [eR, Prod.mk.injEq] at h <;> exact hab ⟨h.2.1, h.2.2.1⟩
        · simp only [eR, Prod.mk.injEq] at h; exact hab ⟨h.2.1, h.2.2.1⟩
        · exact hnL h
      have hdo : doneOp q0 (ι0 + 1) a b ↔ doneOp q0 ι0 a b := by
        rw [doneOp_succ]; constructor
        · rintro (h | h)
          · exact h
          · exact absurd h hab
        · exact Or.inl
      constructor
      · intro h
        left
        simp only [presE, hdbl] at h
        obtain ⟨hcab, hd, hcase⟩ := h
        rw [hdo] at hd
        rcases hcase with ⟨hx, hno⟩ | ⟨-, ha, hb⟩
        · have hno0 : ¬ ∃ q'', a < q'' ∧ F.crossesB q'' b = true ∧ doneOp q0 ι0 q'' b :=
            fun ⟨q'', h1, h2, h3⟩ => hno ⟨q'', h1, h2, (doneOp_succ _ _ _ _).2 (Or.inl h3)⟩
          refine ⟨⟨hcab, hd, Or.inl ⟨hx, hno0⟩⟩, fun he => ?_, fun he => ?_⟩
          · obtain ⟨hb, ha⟩ := (F.curLow_eq_R q0 ι0 a b x hc hcab hd ⟨hx, hno0⟩).1 he
            exact hno ⟨q0, ha, hb ▸ hc, (doneOp_succ _ _ _ _).2 (Or.inr ⟨rfl, hb⟩)⟩
          · rcases hhk with ⟨h4, -⟩ | ⟨-, h4⟩ <;> rw [← he] at h4 <;> simp at h4
            have : F.lowIdx b ≤ 1 := by unfold lowIdx; split_ifs <;> omega
            omega
        · simp only [Option.some.injEq] at hb
          exact absurd ⟨ha, hb.symm⟩ hab
      · rintro (⟨h0, hne, hne2⟩ | h)
        · simp only [presE] at h0
          obtain ⟨hcab, hd, hcase⟩ := h0
          simp only [presE, hdbl]
          refine ⟨hcab, hdo.2 hd, ?_⟩
          rcases hcase with ⟨hx, hno⟩ | ⟨hx, ha, hb⟩
          · left
            refine ⟨hx, ?_⟩
            rintro ⟨q'', h1, h2, h3⟩
            rcases (doneOp_succ _ _ _ _).1 h3 with h3 | ⟨h4, h5⟩
            · exact hno ⟨q'', h1, h2, h3⟩
            · exact hne ((F.curLow_eq_R q0 ι0 a b x hc hcab hd ⟨hx, hno⟩).2 ⟨h5, h4 ▸ h1⟩)
          · exfalso; apply hne2
            unfold headAt; rw [hb, hx, ha]; rfl
        · exact absurd h hnew'
  · simp only [presE, false_and, false_or]
    constructor
    · rintro ⟨⟩
    · rintro (h | h | ⟨k, h⟩)
      · split_ifs at h <;> simp [eR] at h
      · simp [eR] at h
      · simp [eL] at h


theorem headAt_succ_c (q0 ι0 : ℕ) (hc : F.crossesB q0 ι0 = true) : F.headAt q0 (ι0 + 1) = eR q0 ι0 2 := by
  unfold headAt; rw [F.lastX_succ_c q0 ι0 hc]

theorem slotArc_ne_headAt (q0 ι0 q' : ℕ) (hq0 : q0 < F.NN) (hq' : q' < F.NN) (h : q0 < q') :
    F.slotArc q' ≠ F.headAt q0 ι0 := by
  intro he
  unfold headAt at he
  rcases hx : F.lastX q0 ι0 with _ | ι' <;> rw [hx] at he
  · exact absurd (F.slotArc_inj q' q0 hq' hq0 he) (by omega)
  · simp [slotArc, eSlot, eR] at he

theorem presX_succ_c (q0 ι0 : ℕ) (hc : F.crossesB q0 ι0 = true) (x y : Code) :
    F.presX q0 (ι0 + 1) (x, y) ↔ (F.presX q0 ι0 (x, y) ∧ (x, y) ≠ (F.headAt q0 ι0, F.tgtAt q0 q0)) ∨
      (x, y) = (eR q0 ι0 2, F.tgtAt q0 q0) := by
  have hq0 := (F.crosses_lt q0 ι0 hc).1
  unfold presX
  rw [F.headAt_succ_c q0 ι0 hc]
  constructor
  · rintro (⟨-, h⟩ | ⟨q', h1, h2, h⟩)
    · exact Or.inr h
    · refine Or.inl ⟨Or.inr ⟨q', h1, h2, h⟩, fun he => ?_⟩
      rw [h] at he; simp only [Prod.mk.injEq] at he
      exact F.slotArc_ne_headAt q0 ι0 q' hq0 h2 h1 he.1
  · rintro (⟨⟨-, h⟩ | ⟨q', h1, h2, h⟩, hne⟩ | h)
    · exact absurd h hne
    · exact Or.inr ⟨q', h1, h2, h⟩
    · exact Or.inl ⟨hq0, h⟩

theorem code_ne_x {a b : Code} (h : a.2.2.2 ≠ b.2.2.2) : a ≠ b := fun e => h (by rw [e])
theorem code_ne_k {a b : Code} (h : a.1 ≠ b.1) : a ≠ b := fun e => h (by rw [e])

theorem curLow_notX (q0 ι0 : ℕ) (x y : Code) (hxy : F.presX q0 ι0 (x, y)) :
    x ≠ F.curLow q0 ι0 ∧ y ≠ F.curLow q0 ι0 := by
  have hcl := F.curLow_kind q0 ι0
  rcases hxy with ⟨-, h⟩ | ⟨q', -, -, h⟩ <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · have hhk := F.headAt_kind q0 ι0
    have htk := F.tgtAt_kind q0 q0
    constructor
    · intro he; rw [he] at hhk
      rcases hhk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hcl with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    · intro he; rw [he] at htk
      rcases htk with h1 | ⟨h1, h2⟩ <;> rcases hcl with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · constructor
    · intro he; rw [← he] at hcl; simp [slotArc, eSlot] at hcl
    · have := F.tgtAt_kind q' q0
      intro he; rw [he] at this
      rcases this with h1 | ⟨h1, h2⟩ <;> rcases hcl with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

theorem head_only (q0 ι0 : ℕ) (hq0 : q0 < F.NN) (x y : Code) (hxy : F.presX q0 ι0 (x, y))
    (hp : x = F.headAt q0 ι0 ∨ y = F.headAt q0 ι0) : (x, y) = (F.headAt q0 ι0, F.tgtAt q0 q0) := by
  rcases hxy with ⟨-, h⟩ | ⟨q', h1, h2, h⟩
  · exact h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exfalso
    rcases hp with hp | hp
    · exact F.slotArc_ne_headAt q0 ι0 q' hq0 h2 h1 hp
    · have := F.tgtAt_kind q' q0
      have hhk := F.headAt_kind q0 ι0
      rw [hp] at this; rcases this with h3 | ⟨h3, -⟩ <;> rcases hhk with ⟨h4, -⟩ | ⟨h4, -⟩ <;> omega

theorem headAt_ne_tgtAt (q0 ι0 q : ℕ) : F.headAt q0 ι0 ≠ F.tgtAt q q0 := by
  have hhk := F.headAt_kind q0 ι0
  have htk := F.tgtAt_kind q q0
  intro he; rw [he] at hhk
  rcases hhk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases htk with h3 | ⟨h3, h4⟩ <;> omega

theorem newLad_tl (q0 ι0 : ℕ) (k : Fin 14) :
    F.tlU (eL q0 (ι0 + 1) k) = match Inst.ladTl k with | some i => vL q0 (ι0 + 1) i | none => if k = 0 then F.tlU (F.headAt q0 ι0) else F.tlU (if F.down ι0 then eR q0 ι0 0 else eR q0 ι0 1) := by
  have hhk := F.headAt_kind q0 ι0
  have hA : F.Aarc q0 (ι0 + 1) = F.headAt q0 ι0 := by unfold Aarc kappaIdx; simp
  have hB : F.Barc q0 (ι0 + 1) = eR q0 ι0 (if F.down ι0 then 0 else 1) := by unfold Barc; simp
  have hpA : (F.headAt q0 ι0).1 ≠ 5 := by rcases hhk with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hB5 : (if F.down ι0 then eR q0 ι0 0 else eR q0 ι0 1).1 ≠ 5 := by split_ifs <;> simp [eR]
  rw [F.tlU_ne5 _ hpA, F.tlU_ne5 _ hB5]
  have hN : ladTlN k.val = (Inst.ladTl k).map Fin.val := by unfold ladTlN; rw [dif_pos k.isLt]
  rcases h : Inst.ladTl k with _ | i
  · rw [h] at hN
    simp only [eL, tlU, hN, Option.map_none]
    by_cases hk : k = 0
    · rw [if_pos (by rw [hk]; rfl), if_pos hk, hA]
    · rw [if_neg (show ¬ (k.val = 0) from fun h' => hk (Fin.ext h')), if_neg hk, hB]; split_ifs <;> rfl
  · rw [h] at hN
    simp only [eL, tlU, hN, Option.map_some]

theorem newLad_hd (q0 ι0 : ℕ) (k : Fin 14) :
    F.hdU (eL q0 (ι0 + 1) k) = match Inst.ladHd k with | some i => vL q0 (ι0 + 1) i | none => if k = 1 then F.hdU (F.headAt q0 ι0) else F.hdU (if F.down ι0 then eR q0 ι0 0 else eR q0 ι0 1) := by
  have hhk := F.headAt_kind q0 ι0
  have hA : F.Aarc q0 (ι0 + 1) = F.headAt q0 ι0 := by unfold Aarc kappaIdx; simp
  have hB : F.Barc q0 (ι0 + 1) = eR q0 ι0 (if F.down ι0 then 0 else 1) := by unfold Barc; simp
  have hpA : (F.headAt q0 ι0).1 ≠ 5 := by rcases hhk with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hB5 : (if F.down ι0 then eR q0 ι0 0 else eR q0 ι0 1).1 ≠ 5 := by split_ifs <;> simp [eR]
  rw [F.hdU_ne5 _ hpA, F.hdU_ne5 _ hB5]
  have hN : ladHdN k.val = (Inst.ladHd k).map Fin.val := by unfold ladHdN; rw [dif_pos k.isLt]
  rcases h : Inst.ladHd k with _ | i
  · rw [h] at hN
    simp only [eL, hdU, hN, Option.map_none]
    by_cases hk : k = 1
    · rw [if_pos (by rw [hk]; rfl), if_pos hk, hA]
    · rw [if_neg (show ¬ (k.val = 1) from fun h' => hk (Fin.ext h')), if_neg hk, hB]; split_ifs <;> rfl
  · rw [h] at hN
    simp only [eL, hdU, hN, Option.map_some]

theorem step_cross (q0 ι0 : ℕ) (hc : F.crossesB q0 ι0 = true) :
    (F.stg q0 ι0).inst.HasTour ↔ (F.stg q0 (ι0 + 1)).inst.HasTour := by
  have hq0 := (F.crosses_lt q0 ι0 hc).1
  refine crossS_iff (F.stg q0 ι0) (F.stg q0 (ι0 + 1)) (F.curLow q0 ι0) (vR q0 ι0) (eR q0 ι0 0)
    (eR q0 ι0 1) (eR q0 ι0 2) (F.headAt q0 ι0) (F.tgtAt q0 q0) (F.down ι0)
    (fun i => vL q0 (ι0 + 1) i) (fun k => eL q0 (ι0 + 1) k)
    (F.curLow_pres q0 ι0 hc) (fun e he h => F.curLow_forced q0 ι0 hc e he h)
    (fun pr hpr => F.curLow_notX q0 ι0 pr.1 pr.2 hpr) (Or.inl ⟨hq0, rfl⟩)
    (fun x y hxy hp => F.head_only q0 ι0 hq0 x y hxy hp) (F.headAt_ne_tgtAt q0 ι0 q0)
    ?_ ?_ ?_ ?_ (code_ne_x (by simp [eR])) (code_ne_x (by simp [eR])) (code_ne_x (by simp [eR]))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun i => code_ne_k (by simp [vL, vR]))
    ?_ ?_ (fun k => ⟨code_ne_k (by simp [eL, eR]), code_ne_k (by simp [eL, eR]),
      code_ne_k (by simp [eL, eR])⟩)
    (fun k => F.newLad_tl q0 ι0 k) (fun k => F.newLad_hd q0 ι0 k)
    (fun v => F.presV_succ_c q0 ι0 hc v) (fun e => F.presE_succ_c q0 ι0 hc e)
    (fun x y => F.presX_succ_c q0 ι0 hc x y)
  · show ¬ F.presV q0 ι0 (vR q0 ι0); simp [doneOp]
  · show ¬ F.presE q0 ι0 (eR q0 ι0 0); simp [presE, eR, doneOp]
  · show ¬ F.presE q0 ι0 (eR q0 ι0 1); simp [presE, eR, doneOp]
  · show ¬ F.presE q0 ι0 (eR q0 ι0 2); simp [presE, eR, doneOp]
  · show F.tlU (eR q0 ι0 0) = F.tlU (F.curLow q0 ι0)
    rw [F.tl_curLow]; simp only [eR, tlU, tl0]; split_ifs <;> simp_all
  · show F.hdU (eR q0 ι0 0) = vR q0 ι0; simp only [eR, hdU, hd0]; split_ifs <;> simp_all [vR]
  · show F.tlU (eR q0 ι0 1) = vR q0 ι0; simp only [eR, tlU, tl0]; split_ifs <;> simp_all [vR]
  · show F.hdU (eR q0 ι0 1) = F.hdU (F.curLow q0 ι0)
    rw [F.hd_curLow]; simp only [eR, hdU, hd0]; split_ifs <;> simp_all
  · show F.tlU (eR q0 ι0 2) = F.tlU (if F.down ι0 then eR q0 ι0 0 else eR q0 ι0 1)
    split_ifs with hd <;> simp only [eR, tlU, tl0] <;> simp [hd]
  · show F.hdU (eR q0 ι0 2) = F.hdU (if F.down ι0 then eR q0 ι0 0 else eR q0 ι0 1)
    split_ifs with hd <;> simp only [eR, hdU, hd0] <;> simp [hd]
  · intro i j h; exact Fin.ext (congrArg (fun z : Code => z.2.2.2) h)
  · intro i; show ¬ F.presV q0 ι0 (vL q0 (ι0 + 1) i); simp [ladP, doneOp]
  · intro i j h; exact Fin.ext (congrArg (fun z : Code => z.2.2.2) h)
  · intro k; show ¬ F.presE q0 ι0 (eL q0 (ι0 + 1) k); simp [presE, eL, ladP, doneOp]


/-! ### the final step of a line -/

theorem col_inj_lit (q q' : ℕ) (hq : q < F.NN) (hq' : q' < F.NN) (h : F.col q = F.col q') :
    F.litN q = F.litN q' := by
  have h1 := F.litN_lt q hq
  have h2 := F.litN_lt q' hq'
  unfold col at h
  generalize F.litN q = l1 at h h1 ⊢
  generalize F.litN q' = l2 at h h2 ⊢
  obtain ⟨s1, i1⟩ := l1
  obtain ⟨s2, i2⟩ := l2
  simp only at h h1 h2
  cases s1 <;> cases s2 <;> simp only [Prod.mk.injEq, true_and, Bool.false_eq_true, false_and,
    Bool.true_eq_false, if_true, if_false] at h ⊢ <;> omega

theorem portC_eq_iff (q q' : ℕ) (hq : q < F.NN) (hq' : q' < F.NN) :
    F.portC q = F.portC q' ↔ F.col q = F.col q' := by
  constructor
  · intro h
    simp only [portC, eOval, Prod.mk.injEq] at h
    unfold col; rw [h.2.1]
    have : (F.litN q).1 = (F.litN q').1 := by
      have h2 := h.2.2.1
      revert h2; cases (F.litN q).1 <;> cases (F.litN q').1 <;> simp
    rw [this]
  · intro h; unfold portC; rw [F.col_inj_lit q q' hq hq' h]

theorem tgtAt_eq_iff (q q' q0 : ℕ) (hq : q < F.NN) (hq' : q' < F.NN) :
    F.tgtAt q q0 = F.tgtAt q' q0 ↔ F.col q = F.col q' := by
  constructor
  · intro h
    unfold tgtAt at h
    rcases h1 : F.lastOcc (F.col q) q0 with _ | a <;> rcases h2 : F.lastOcc (F.col q') q0 with _ | b <;>
      rw [h1, h2] at h
    · exact (F.portC_eq_iff q q' hq hq').1 h
    · simp [portC, eOval, eL] at h
    · simp [portC, eOval, eL] at h
    · simp only [eL, Prod.mk.injEq] at h
      obtain ⟨-, h3, -⟩ := h
      subst h3
      rw [← ((F.lastOcc_spec _ _ _).1 h1).2.1, ← ((F.lastOcc_spec _ _ _).1 h2).2.1]
  · intro h; unfold tgtAt; rw [h, show F.portC q = F.portC q' from (F.portC_eq_iff q q' hq hq').2 h]

theorem tgtAt_succ (q' q0 : ℕ) :
    F.tgtAt q' (q0 + 1) = if F.col q0 = F.col q' then eL q0 0 8 else F.tgtAt q' q0 := by
  unfold tgtAt lastOcc
  rw [maxBelow_succ]
  by_cases h : F.col q0 = F.col q' <;> simp [h]

theorem tlU_tgtAt (q q0 : ℕ) : F.tlU (F.tgtAt q q0) = F.tl0 (F.tgtAt q q0) := by
  unfold tgtAt
  rcases F.lastOcc (F.col q) q0 with _ | q''
  · exact F.tlU_ne5 _ (by simp [portC, eOval])
  · simp [eL, tlU, tl0, show ladTlN 8 = some 6 by decide]

theorem hdU_tgtAt (q q0 : ℕ) : F.hdU (F.tgtAt q q0) = F.hd0 (F.tgtAt q q0) := by
  unfold tgtAt
  rcases F.lastOcc (F.col q) q0 with _ | q''
  · exact F.hdU_ne5 _ (by simp [portC, eOval])
  · simp [eL, hdU, hd0, show ladHdN 8 = some 5 by decide]

theorem doneOp_final (q0 q ι : ℕ) (hc : F.crossesB q ι = true) :
    doneOp (q0 + 1) 0 q ι ↔ doneOp q0 F.II q ι := by
  have := (F.crosses_lt q ι hc).2
  unfold doneOp; omega

theorem ladP_final (q0 q κ : ℕ) (hq0 : q0 < F.NN) :
    F.ladP (q0 + 1) 0 q κ ↔ F.ladP q0 F.II q κ ∨ (q = q0 ∧ κ = 0) := by
  unfold ladP
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rcases Nat.lt_or_ge q q0 with h4 | h4
      · exact Or.inl (Or.inl ⟨h1, h4, h3⟩)
      · exact Or.inr ⟨by omega, h1⟩
    · exact Or.inl (Or.inr ⟨h1, h2, (F.doneOp_final q0 q (κ - 1) h2).1 h3⟩)
  · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨h1, by omega, h3⟩
    · exact Or.inr ⟨h1, h2, (F.doneOp_final q0 q (κ - 1) h2).2 h3⟩
    · exact Or.inl ⟨rfl, by omega, hq0⟩

theorem presV_final (q0 : ℕ) (hq0 : q0 < F.NN) (v : Code) :
    F.presV (q0 + 1) 0 v ↔ F.presV q0 F.II v ∨ ∃ i : Fin 8, vL q0 0 i = v := by
  obtain ⟨k, a, b, x⟩ := v
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · simp [presV, vL]
  · simp [presV, vL]
  · simp [presV, vL]
  · simp [presV, vL]
  · simp [presV, vL]
  · simp only [presV, vL, Prod.mk.injEq, true_and]
    rw [F.ladP_final q0 a b hq0]
    constructor
    · rintro ⟨hx, h | ⟨h1, h2⟩⟩
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨⟨x, hx⟩, h1.symm, h2.symm, rfl⟩
    · rintro (⟨hx, h⟩ | ⟨i, h1, h2, h3⟩)
      · exact ⟨hx, Or.inl h⟩
      · rw [← h3]; exact ⟨i.isLt, Or.inr ⟨h1.symm, h2.symm⟩⟩
  · simp only [presV, vL, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, h1, h2⟩; exact Or.inl ⟨hx, h1, (F.doneOp_final q0 a b h1).1 h2⟩
    · rintro (⟨hx, h1, h2⟩ | ⟨i, h⟩)
      · exact ⟨hx, h1, (F.doneOp_final q0 a b h1).2 h2⟩
      · exact absurd h.1 (by decide)
  · simp [presV, vL]


theorem portCol_eq (q i o : ℕ) (hq : q < F.NN) (hi : i < F.n) (ho : o < 2) (h : F.col q = F.portCol i o) :
    F.portC q = (0, i, o, 0) := by
  have hl := F.litN_lt q hq
  unfold col portCol at h
  unfold portC eOval
  generalize F.litN q = l at h hl ⊢
  obtain ⟨s1, l2⟩ := l
  simp only at h hl ⊢
  by_cases ho0 : o = 0
  · subst ho0
    cases s1 <;> simp only [Bool.false_eq_true, if_false, if_true, Prod.mk.injEq, true_and,
      and_true] at h ⊢ <;> first | omega | (exfalso; omega)
  · cases s1 <;> simp only [Bool.false_eq_true, if_false, if_true, ho0, Prod.mk.injEq, true_and,
      and_true] at h ⊢ <;> first | omega | (exfalso; omega)

theorem lastX_zero (q : ℕ) : F.lastX q 0 = none := by unfold lastX maxBelow; simp

theorem presE_final (q0 : ℕ) (hq0 : q0 < F.NN) (e : Code) :
    F.presE (q0 + 1) 0 e ↔ (F.presE q0 F.II e ∧ e ≠ F.headAt q0 F.II ∧ e ≠ F.tgtAt q0 q0) ∨
      ∃ k : Fin 14, eL q0 0 k = e := by
  have hhk := F.headAt_kind q0 F.II
  have htk := F.tgtAt_kind q0 q0
  obtain ⟨k, a, b, x⟩ := e
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · -- port arcs
    have h1 : (0, a, b, x) ≠ F.headAt q0 F.II := fun h => by rw [← h] at hhk; simp at hhk
    simp only [presE]
    constructor
    · rintro ⟨ha, hb, hx, h⟩
      left
      refine ⟨⟨ha, hb, hx, fun q' h2 h3 => h q' (by omega) h3⟩, h1, fun he => ?_⟩
      unfold tgtAt at he
      rcases hlo : F.lastOcc (F.col q0) q0 with _ | q'' <;> simp only [hlo] at he
      · apply h q0 (by omega) hq0
        rw [← F.portCol_litN]
        simp only [portC, eOval, Prod.mk.injEq] at he
        rw [← he.2.1, ← he.2.2.1]
      · simp [eL] at he
    · rintro (⟨⟨ha, hb, hx, h⟩, -, hne⟩ | ⟨k, hk⟩)
      · refine ⟨ha, hb, hx, fun q' h2 h3 => ?_⟩
        rcases Nat.lt_or_ge q' q0 with h4 | h4
        · exact h q' h4 h3
        · have : q' = q0 := by omega
          subst this
          intro hc
          apply hne
          subst hx
          have hlo : F.lastOcc (F.col q') q' = none := by
            rw [F.lastOcc_none]; intro x hx'; rw [hc]; exact h x hx' (by omega)
          unfold tgtAt; rw [hlo]; exact (F.portCol_eq q' a b hq0 ha hb hc).symm
      · simp [eL] at hk
  · have h1 : (1, a, b, x) ≠ F.headAt q0 F.II := fun h => by rw [← h] at hhk; simp at hhk
    have h2 : (1, a, b, x) ≠ F.tgtAt q0 q0 := fun h => by rw [← h] at htk; simp at htk
    simp only [presE]
    constructor
    · intro h; exact Or.inl ⟨h, h1, h2⟩
    · rintro (⟨h, -, -⟩ | ⟨k, hk⟩)
      · exact h
      · simp [eL] at hk
  · -- slot arcs
    have h2 : (2, a, b, x) ≠ F.tgtAt q0 q0 := fun h => by rw [← h] at htk; simp at htk
    have hst : ∀ q, F.started (q0 + 1) 0 q ↔ q < q0 + 1 := by
      intro q; unfold started; rw [F.lastX_zero]; simp
    simp only [presE, hst]
    constructor
    · rintro ⟨ha, hb, hx, h⟩
      left
      refine ⟨⟨ha, hb, hx, ?_⟩, ?_, h2⟩
      · rcases h with h | h
        · exact Or.inl h
        · right; unfold started; omega
      · intro he
        rcases h with h | h
        · rcases hhk with ⟨-, h4⟩ | ⟨h4, -⟩ <;> rw [← he] at h4 <;> simp at h4 <;> omega
        · have e2 := F.slotArc_of_line a b ha hb
          unfold headAt at he
          rcases hx' : F.lastX q0 F.II with _ | ι'
          · rw [hx'] at he
            have hx0 : x = 0 := by
              have := congrArg (fun z : Code => z.2.2.2) he; simp [slotArc, eSlot] at this; exact this
            subst hx0
            have : F.slotLine a b = q0 := by
              apply F.slotArc_inj _ _ (by unfold slotLine NN at *; omega) hq0
              rw [e2, he]
            omega
          · rw [hx'] at he; simp [eR] at he
    · rintro (⟨⟨ha, hb, hx, h⟩, h1, -⟩ | ⟨k, hk⟩)
      · refine ⟨ha, hb, hx, ?_⟩
        rcases h with h | h
        · exact Or.inl h
        · by_cases hx0 : x = 0
          · subst hx0
            right
            unfold started at h
            push Not at h
            obtain ⟨h4, h5⟩ := h
            intro h6
            rcases Nat.lt_or_ge (F.slotLine a b) q0 with h7 | h7
            · omega
            · have h8 : F.slotLine a b = q0 := by omega
              apply h1
              have h9 := h5 h8
              unfold headAt
              rcases hx' : F.lastX q0 F.II with _ | ι'
              · rw [← h8, F.slotArc_of_line a b ha hb]
              · rw [hx'] at h9; simp at h9
          · exact Or.inl hx0
      · simp [eL] at hk
  · have h1 : (3, a, b, x) ≠ F.headAt q0 F.II := fun h => by rw [← h] at hhk; simp at hhk
    have h2 : (3, a, b, x) ≠ F.tgtAt q0 q0 := fun h => by rw [← h] at htk; simp at htk
    simp only [presE]
    constructor
    · intro h; exact Or.inl ⟨h, h1, h2⟩
    · rintro (⟨h, -, -⟩ | ⟨k, hk⟩)
      · exact h
      · simp [eL] at hk
  · have h1 : (4, a, b, x) ≠ F.headAt q0 F.II := fun h => by rw [← h] at hhk; simp at hhk
    have h2 : (4, a, b, x) ≠ F.tgtAt q0 q0 := fun h => by rw [← h] at htk; simp at htk
    simp only [presE]
    constructor
    · intro h; exact Or.inl ⟨h, h1, h2⟩
    · rintro (⟨h, -, -⟩ | ⟨k, hk⟩)
      · exact h
      · simp [eL] at hk
  · -- ladder arcs
    have h1 : (5, a, b, x) ≠ F.headAt q0 F.II := fun h => by rw [← h] at hhk; simp at hhk
    have hrem : ∀ q'' x, (F.crossesB q'' (F.rungCh a (x - 10)) = true ∧
        doneOp (q0 + 1) 0 q'' (F.rungCh a (x - 10))) ↔
        (F.crossesB q'' (F.rungCh a (x - 10)) = true ∧ doneOp q0 F.II q'' (F.rungCh a (x - 10))) := by
      intro q'' x
      constructor
      · rintro ⟨h2, h3⟩; exact ⟨h2, (F.doneOp_final q0 _ _ h2).1 h3⟩
      · rintro ⟨h2, h3⟩; exact ⟨h2, (F.doneOp_final q0 _ _ h2).2 h3⟩
    by_cases hab : a = q0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [presE]
      rw [F.ladP_final a a 0 hq0]
      have hnl : ¬ F.ladP a F.II a 0 := by unfold ladP; omega
      constructor
      · rintro ⟨hx, -, -⟩
        exact Or.inr ⟨⟨x, hx⟩, rfl⟩
      · rintro (⟨⟨-, hl, -⟩, -⟩ | ⟨k, hk⟩)
        · exact absurd hl hnl
        · simp only [eL, Prod.mk.injEq] at hk
          refine ⟨by rw [← hk.2.2.2]; exact k.isLt, Or.inr ⟨rfl, rfl⟩, ?_⟩
          rintro ⟨-, ⟨-, q'', h3, h4, -⟩ | ⟨h3, h4, q'', h5, h6⟩⟩
          · omega
          · -- a crossing of the own fresh rung is not done
            have hr := hk.2.2.2
            have hx' : x - 10 < 4 := by omega
            have h7 := F.crosses_owner_lt q'' _ h5
            rw [F.rungCh_owner a (x - 10) hq0 hx'] at h7
            unfold doneOp at h6; omega
    · have hnew : ¬ ∃ k : Fin 14, eL q0 0 k = (5, a, b, x) := by
        rintro ⟨k, hk⟩; simp only [eL, Prod.mk.injEq] at hk; exact hab ⟨hk.2.1.symm, hk.2.2.1.symm⟩
      have key : ∀ h0 : F.presE q0 F.II (5, a, b, x),
          ((5, a, b, x) = F.tgtAt q0 q0 ↔ (b = 0 ∧ x = 8 ∧ a < q0 ∧ F.col q0 = F.col a)) := by
        intro h0
        simp only [presE] at h0
        obtain ⟨-, hl, hr⟩ := h0
        constructor
        · intro he
          unfold tgtAt at he
          rcases hlo : F.lastOcc (F.col q0) q0 with _ | q'' <;> rw [hlo] at he
          · simp [portC, eOval] at he
          · simp only [eL, Prod.mk.injEq] at he
            obtain ⟨-, rfl, rfl, rfl⟩ := he
            obtain ⟨h3, h4, -⟩ := (F.lastOcc_spec _ _ _).1 hlo
            exact ⟨rfl, rfl, h3, h4.symm⟩
        · rintro ⟨rfl, rfl, h3, h4⟩
          unfold tgtAt
          have : F.lastOcc (F.col q0) q0 = some a := by
            rw [F.lastOcc_spec]
            refine ⟨h3, h4.symm, fun q'' h5 h6 h7 => hr ⟨rfl, Or.inl ⟨rfl, q'', h5, h6, ?_⟩⟩⟩
            rw [h7, h4]
          rw [this]; rfl
      constructor
      · intro h
        left
        simp only [presE] at h
        obtain ⟨hx, hl, hr⟩ := h
        rw [F.ladP_final q0 a b hq0] at hl
        rcases hl with hl | ⟨h3, h4⟩
        · have hr0 : ¬ F.remL q0 F.II a b x := by
            rintro ⟨h0, ⟨h5, q'', h6, h7, h8⟩ | ⟨h5, h6, q'', h7⟩⟩
            · exact hr ⟨h0, Or.inl ⟨h5, q'', h6, by omega, h8⟩⟩
            · exact hr ⟨h0, Or.inr ⟨h5, h6, q'', (hrem q'' x).2 h7⟩⟩
          have h0 : F.presE q0 F.II (5, a, b, x) := ⟨hx, hl, hr0⟩
          refine ⟨h0, h1, fun he => ?_⟩
          obtain ⟨h5, h6, h7, h8⟩ := (key h0).1 he
          exact hr ⟨h5, Or.inl ⟨h6, q0, h7, by omega, h8⟩⟩
        · exact absurd ⟨h3, h4⟩ hab
      · rintro (⟨h0, -, hne⟩ | h)
        · have h0' := h0
          simp only [presE] at h0' ⊢
          obtain ⟨hx, hl, hr⟩ := h0'
          refine ⟨hx, (F.ladP_final q0 a b hq0).2 (Or.inl hl), ?_⟩
          rintro ⟨h5, ⟨h6, q'', h7, h8, h9⟩ | ⟨h6, h7, q'', h8⟩⟩
          · rcases Nat.lt_or_ge q'' q0 with h10 | h10
            · exact hr ⟨h5, Or.inl ⟨h6, q'', h7, h10, h9⟩⟩
            · have : q'' = q0 := by omega
              subst this
              exact hne ((key h0).2 ⟨h5, h6, h7, h9⟩)
          · exact hr ⟨h5, Or.inr ⟨h6, h7, q'', (hrem q'' x).1 h8⟩⟩
        · exact absurd h hnew
  · -- R arcs
    have h2 : (6, a, b, x) ≠ F.tgtAt q0 q0 := fun h => by rw [← h] at htk; simp at htk
    have hnew : ¬ ∃ k : Fin 14, eL q0 0 k = (6, a, b, x) := by rintro ⟨k, hk⟩; simp [eL] at hk
    simp only [presE, F.lastX_zero]
    constructor
    · rintro ⟨h3, h4, (⟨hx, hno⟩ | ⟨-, -, h5⟩)⟩
      · left
        have h4' := (F.doneOp_final q0 a b h3).1 h4
        have hno' : ¬ ∃ q'', a < q'' ∧ F.crossesB q'' b = true ∧ doneOp q0 F.II q'' b :=
          fun ⟨q'', h5, h6, h7⟩ => hno ⟨q'', h5, h6, (F.doneOp_final q0 q'' b h6).2 h7⟩
        refine ⟨⟨h3, h4', Or.inl ⟨hx, hno'⟩⟩, fun he => ?_, h2⟩
        rcases hhk with ⟨h6, -⟩ | ⟨-, h6⟩ <;> rw [← he] at h6 <;> simp at h6
        have : F.lowIdx b ≤ 1 := by unfold lowIdx; split_ifs <;> omega
        omega
      · simp at h5
    · rintro (⟨⟨h3, h4, h5⟩, hne, -⟩ | h)
      · refine ⟨h3, (F.doneOp_final q0 a b h3).2 h4, ?_⟩
        rcases h5 with ⟨hx, hno⟩ | ⟨hx, ha, hb⟩
        · left
          exact ⟨hx, fun ⟨q'', h6, h7, h8⟩ => hno ⟨q'', h6, h7, (F.doneOp_final q0 q'' b h7).1 h8⟩⟩
        · exfalso; apply hne; unfold headAt; rw [hb, hx, ha]; rfl
      · exact absurd h hnew
  · simp only [presE, false_and, false_or]
    constructor
    · rintro ⟨⟩
    · rintro ⟨k, h⟩; simp [eL] at h

theorem headAt_zero (q : ℕ) : F.headAt q 0 = F.slotArc q := by unfold headAt; rw [F.lastX_zero]

theorem presX_final (q0 : ℕ) (hq0 : q0 < F.NN) (x y : Code) :
    F.presX (q0 + 1) 0 (x, y) ↔ ∃ p q, F.presX q0 F.II (p, q) ∧
      (p, q) ≠ (F.headAt q0 F.II, F.tgtAt q0 q0) ∧
      x = rdS (Ω := F.Om) (F.headAt q0 F.II) (F.tgtAt q0 q0) (fun k => eL q0 0 k) p ∧
      y = rdS (Ω := F.Om) (F.headAt q0 F.II) (F.tgtAt q0 q0) (fun k => eL q0 0 k) q := by
  have hhk := F.headAt_kind q0 F.II
  have hrdS : ∀ e : Code, rdS (Ω := F.Om) (F.headAt q0 F.II) (F.tgtAt q0 q0) (fun k => eL q0 0 k) e =
      if e = F.headAt q0 F.II then eL q0 0 5 else if e = F.tgtAt q0 q0 then eL q0 0 8 else e := by
    intro e; unfold rdS; congr
  have hrd1 : ∀ q', q0 < q' → q' < F.NN →
      rdS (Ω := F.Om) (F.headAt q0 F.II) (F.tgtAt q0 q0) (fun k => eL q0 0 k) (F.slotArc q') = F.slotArc q' := by
    intro q' h1 h2
    rw [hrdS, if_neg (F.slotArc_ne_headAt q0 F.II q' hq0 h2 h1)]
    rw [if_neg (fun h => by have := F.tgtAt_kind q0 q0; rw [← h] at this; simp [slotArc, eSlot] at this)]
  have hrd2 : ∀ q', q0 < q' → q' < F.NN →
      rdS (Ω := F.Om) (F.headAt q0 F.II) (F.tgtAt q0 q0) (fun k => eL q0 0 k) (F.tgtAt q' q0) =
        F.tgtAt q' (q0 + 1) := by
    intro q' h1 h2
    rw [hrdS, if_neg (fun h => F.headAt_ne_tgtAt q0 F.II q' h.symm), F.tgtAt_succ]
    by_cases hc : F.col q0 = F.col q'
    · rw [if_pos ((F.tgtAt_eq_iff q' q0 q0 h2 hq0).2 hc.symm), if_pos hc]
    · rw [if_neg (fun h => hc ((F.tgtAt_eq_iff q' q0 q0 h2 hq0).1 h).symm), if_neg hc]
  unfold presX
  rw [F.headAt_zero]
  constructor
  · rintro (⟨h1, h⟩ | ⟨q', h1, h2, h⟩)
    · simp only [Prod.mk.injEq] at h
      refine ⟨F.slotArc (q0 + 1), F.tgtAt (q0 + 1) q0, Or.inr ⟨q0 + 1, by omega, h1, rfl⟩, ?_, ?_, ?_⟩
      · intro he; simp only [Prod.mk.injEq] at he
        exact F.slotArc_ne_headAt q0 F.II (q0 + 1) hq0 h1 (by omega) he.1
      · rw [hrd1 _ (by omega) h1]; exact h.1
      · rw [hrd2 _ (by omega) h1]; exact h.2
    · simp only [Prod.mk.injEq] at h
      refine ⟨F.slotArc q', F.tgtAt q' q0, Or.inr ⟨q', by omega, h2, rfl⟩, ?_, ?_, ?_⟩
      · intro he; simp only [Prod.mk.injEq] at he
        exact F.slotArc_ne_headAt q0 F.II q' hq0 h2 (by omega) he.1
      · rw [hrd1 _ (by omega) h2]; exact h.1
      · rw [hrd2 _ (by omega) h2]; exact h.2
  · rintro ⟨p, q, (⟨-, h⟩ | ⟨q', h1, h2, h⟩), hne, hx, hy⟩
    · exact absurd h hne
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hrd1 q' h1 h2] at hx
      rw [hrd2 q' h1 h2] at hy
      rcases Nat.lt_or_ge (q0 + 1) q' with h3 | h3
      · exact Or.inr ⟨q', h3, h2, by rw [hx, hy]⟩
      · have : q' = q0 + 1 := by omega
        subst this
        exact Or.inl ⟨h2, by rw [hx, hy]⟩


theorem finLad_tl (q0 : ℕ) (k : Fin 14) :
    F.tlU (eL q0 0 k) = match Inst.ladTl k with | some i => vL q0 0 i | none => if k = 0 then F.tlU (F.headAt q0 F.II) else F.tlU (F.tgtAt q0 q0) := by
  have hhk := F.headAt_kind q0 F.II
  have hpA : (F.headAt q0 F.II).1 ≠ 5 := by rcases hhk with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hA : F.Aarc q0 0 = F.headAt q0 F.II := by unfold Aarc kappaIdx; simp
  have hB : F.Barc q0 0 = F.tgtAt q0 q0 := by unfold Barc; simp
  rw [F.tlU_ne5 _ hpA, F.tlU_tgtAt]
  have hN : ladTlN k.val = (Inst.ladTl k).map Fin.val := by unfold ladTlN; rw [dif_pos k.isLt]
  rcases h : Inst.ladTl k with _ | i
  · rw [h] at hN
    simp only [eL, tlU, hN, Option.map_none]
    by_cases hk : k = 0
    · rw [if_pos (by rw [hk]; rfl), if_pos hk, hA]
    · rw [if_neg (show ¬ (k.val = 0) from fun h' => hk (Fin.ext h')), if_neg hk, hB]
  · rw [h] at hN
    simp only [eL, tlU, hN, Option.map_some]

theorem finLad_hd (q0 : ℕ) (k : Fin 14) :
    F.hdU (eL q0 0 k) = match Inst.ladHd k with | some i => vL q0 0 i | none => if k = 1 then F.hdU (F.headAt q0 F.II) else F.hdU (F.tgtAt q0 q0) := by
  have hhk := F.headAt_kind q0 F.II
  have hpA : (F.headAt q0 F.II).1 ≠ 5 := by rcases hhk with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hA : F.Aarc q0 0 = F.headAt q0 F.II := by unfold Aarc kappaIdx; simp
  have hB : F.Barc q0 0 = F.tgtAt q0 q0 := by unfold Barc; simp
  rw [F.hdU_ne5 _ hpA, F.hdU_tgtAt]
  have hN : ladHdN k.val = (Inst.ladHd k).map Fin.val := by unfold ladHdN; rw [dif_pos k.isLt]
  rcases h : Inst.ladHd k with _ | i
  · rw [h] at hN
    simp only [eL, hdU, hN, Option.map_none]
    by_cases hk : k = 1
    · rw [if_pos (by rw [hk]; rfl), if_pos hk, hA]
    · rw [if_neg (show ¬ (k.val = 1) from fun h' => hk (Fin.ext h')), if_neg hk, hB]
  · rw [h] at hN
    simp only [eL, hdU, hN, Option.map_some]

theorem step_final (q0 : ℕ) (hq0 : q0 < F.NN) :
    (F.stg q0 F.II).inst.HasTour ↔ (F.stg (q0 + 1) 0).inst.HasTour := by
  refine realizeS_iff (F.stg q0 F.II) (F.stg (q0 + 1) 0) (F.headAt q0 F.II) (F.tgtAt q0 q0)
    (fun i => vL q0 0 i) (fun k => eL q0 0 k) (F.headAt_pres q0 F.II hq0)
    (F.tgtAt_pres q0 F.II q0 hq0 le_rfl) (F.headAt_ne_tgtAt q0 F.II q0) (Or.inl ⟨hq0, rfl⟩)
    ?_ ?_ ?_ ?_ (fun k => F.finLad_tl q0 k) (fun k => F.finLad_hd q0 k)
    (fun v => F.presV_final q0 hq0 v) (fun e => F.presE_final q0 hq0 e)
    (fun x y => F.presX_final q0 hq0 x y)
  · intro i j h; exact Fin.ext (congrArg (fun z : Code => z.2.2.2) h)
  · intro i; show ¬ F.presV q0 F.II (vL q0 0 i); simp [ladP]
  · intro i j h; exact Fin.ext (congrArg (fun z : Code => z.2.2.2) h)
  · intro k; show ¬ F.presE q0 F.II (eL q0 0 k); simp [presE, eL, ladP]

/-- a whole line: all channel steps then the final ladder -/
theorem step_line (q0 : ℕ) (hq0 : q0 < F.NN) :
    (F.stg q0 0).inst.HasTour ↔ (F.stg (q0 + 1) 0).inst.HasTour := by
  have key : ∀ ι, ι ≤ F.II → ((F.stg q0 0).inst.HasTour ↔ (F.stg q0 ι).inst.HasTour) := by
    intro ι
    induction ι with
    | zero => intro _; exact Iff.rfl
    | succ ι ih =>
      intro h
      refine (ih (by omega)).trans ?_
      rcases hc : F.crossesB q0 ι with _ | _
      · exact F.step_nc q0 ι hc
      · exact F.step_cross q0 ι hc
  exact (key F.II le_rfl).trans (F.step_final q0 hq0)

theorem stg_all :
    (F.stg 0 0).inst.HasTour ↔ (F.stg F.NN 0).inst.HasTour := by
  have key : ∀ q, q ≤ F.NN → ((F.stg 0 0).inst.HasTour ↔ (F.stg q 0).inst.HasTour) := by
    intro q
    induction q with
    | zero => intro _; exact Iff.rfl
    | succ q ih =>
      intro h
      exact (ih (by omega)).trans (F.step_line q (by omega))
  exact key F.NN le_rfl

end PCNF
end PlanarHC

-- ===== TowerBase =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PlanarHC
namespace PCNF
variable (F : PCNF)

/-! ### the primary phase: stage with primaries `< i` realized -/

def presVP (i : ℕ) : Code → Prop
  | (0, a, b, x) => a ≤ 2 * F.n ∧ b = 0 ∧ x = 0
  | (1, a, b, x) => a ≤ F.NN ∧ b = 0 ∧ x = 0
  | (2, a, b, x) => a < F.J ∧ b < F.M ∧ x = 0
  | (3, a, b, x) => a < F.J ∧ b < F.M ∧ x = 0
  | (4, a, b, x) => a < i ∧ b = 0 ∧ x < 8
  | _ => False

def presEP (i : ℕ) : Code → Prop
  | (0, a, b, x) => a < F.n ∧ b < 2 ∧ (x = 0 ∨ (x = 1 ∧ i ≤ a))
  | (1, a, b, x) => a < 2 ∧ b = 0 ∧ x = 0
  | (2, a, b, x) => a < F.J ∧ b < F.M ∧ x < 4
  | (3, a, b, x) => a < F.J ∧ b < F.M ∧ x < 2
  | (4, a, b, x) => a < i ∧ b = 0 ∧ x < 14
  | _ => False

def presXP (i : ℕ) (pr : Code × Code) : Prop :=
  (∃ i', i ≤ i' ∧ i' < F.n ∧ pr = (eOval i' 0 1, eOval i' 1 1)) ∨
  (∃ q, q < F.NN ∧ pr = (F.slotArc q, F.portC q))

theorem wfEP (i : ℕ) (hi : i ≤ F.n) (e : Code) (h : F.presEP i e) :
    F.presVP i (F.tlU e) ∧ F.presVP i (F.hdU e) := by
  obtain ⟨k, a, b, x⟩ := e
  rcases k with _ | _ | _ | _ | _ | k
  · simp only [presEP] at h
    simp only [tlU, hdU, tl0, hd0, vVC, presVP, and_true]; omega
  · simp only [presEP] at h
    obtain ⟨ha, rfl, rfl⟩ := h
    simp only [tlU, hdU, tl0, hd0]
    split_ifs <;> simp [vVC, vSV, presVP]
  · simp only [presEP] at h
    obtain ⟨ha, hb, hx⟩ := h
    have : a * F.M + b < F.NN := by
      unfold NN; have := Nat.mul_le_mul_right F.M (show a + 1 ≤ F.J by omega); rw [Nat.add_mul] at this
      omega
    simp only [tlU, hdU, tl0, hd0]
    split_ifs <;> simp [vEV, vSV, vDV, presVP] <;> omega
  · simp only [presEP] at h
    obtain ⟨ha, hb, hx⟩ := h
    simp only [tlU, hdU, tl0, hd0]
    have := Nat.mod_lt (b + 1) F.hM
    split_ifs <;> simp [vEV, vDV, presVP] <;> omega
  · simp only [presEP] at h
    obtain ⟨ha, rfl, hx⟩ := h
    simp only [tlU, hdU, tl0, hd0]
    constructor
    · rcases hy : ladTlN x with _ | y
      · simp only; split_ifs <;> simp [vVC, presVP] <;> omega
      · simp only [vP, presVP, true_and]; exact ⟨ha, ladTlN_some hy⟩
    · rcases hy : ladHdN x with _ | y
      · simp only; split_ifs <;> simp [vVC, presVP] <;> omega
      · simp only [vP, presVP, true_and]; exact ⟨ha, ladHdN_some hy⟩
  · rcases k with _ | k <;> simp [presEP] at h

theorem wfXP (i : ℕ) (pr : Code × Code) (h : F.presXP i pr) : F.presEP i pr.1 ∧ F.presEP i pr.2 := by
  rcases h with ⟨i', h1, h2, rfl⟩ | ⟨q, hq, rfl⟩
  · simp only [eOval, presEP]
    exact ⟨⟨h2, by omega, Or.inr ⟨trivial, h1⟩⟩, ⟨h2, by omega, Or.inr ⟨trivial, h1⟩⟩⟩
  · constructor
    · simp only [slotArc, eSlot, presEP]
      exact ⟨F.spos_div_lt q hq, Nat.mod_lt _ F.hM, by omega⟩
    · have := F.litN_lt q hq
      simp only [portC, eOval, presEP]
      exact ⟨this, by split_ifs <;> omega, Or.inl trivial⟩

theorem presVP_box (i : ℕ) (hi : i ≤ F.n) (v : Code) (h : F.presVP i v) :
    v.1 < 16 ∧ v.2.1 ≤ F.Bd ∧ v.2.2.1 ≤ F.Bd ∧ v.2.2.2 < 16 := by
  obtain ⟨k, a, b, x⟩ := v
  unfold Bd
  rcases k with _ | _ | _ | _ | _ | k <;> simp only [presVP] at h
  all_goals (try (simp only; omega))

theorem presEP_box (i : ℕ) (hi : i ≤ F.n) (e : Code) (h : F.presEP i e) :
    e.1 < 16 ∧ e.2.1 ≤ F.Bd ∧ e.2.2.1 ≤ F.Bd ∧ e.2.2.2 < 16 := by
  obtain ⟨k, a, b, x⟩ := e
  unfold Bd
  rcases k with _ | _ | _ | _ | _ | k <;> simp only [presEP] at h
  all_goals (try (simp only; omega))

def stgP (i : ℕ) (hi : i ≤ F.n) : Stage F.Om where
  SV := {v | F.presVP i v}
  SE := {e | F.presEP i e}
  X := {pr | F.presXP i pr}
  wfE := fun e he => F.wfEP i hi e he
  wfX := fun pr hpr => F.wfXP i pr hpr
  finV := (box_finite F.Bd).subset (fun v hv => F.presVP_box i hi v hv)
  finE := (box_finite F.Bd).subset (fun e he => F.presEP_box i hi e he)


theorem primLad_tl (i : ℕ) (k : Fin 14) :
    F.tlU (eP i k) = match Inst.ladTl k with | some y => vP i y | none => if k = 0 then F.tlU (eOval i 0 1) else F.tlU (eOval i 1 1) := by
  have hN : ladTlN k.val = (Inst.ladTl k).map Fin.val := by unfold ladTlN; rw [dif_pos k.isLt]
  rcases h : Inst.ladTl k with _ | y
  · rw [h] at hN
    simp only [eP, eOval, tlU, tl0, hN, Option.map_none]
    by_cases hk : k = 0
    · rw [if_pos (by rw [hk]; rfl), if_pos hk]; try simp
    · rw [if_neg (show ¬ (k.val = 0) from fun h' => hk (Fin.ext h')), if_neg hk]
  · rw [h] at hN
    simp only [eP, tlU, tl0, hN, Option.map_some]

theorem primLad_hd (i : ℕ) (k : Fin 14) :
    F.hdU (eP i k) = match Inst.ladHd k with | some y => vP i y | none => if k = 1 then F.hdU (eOval i 0 1) else F.hdU (eOval i 1 1) := by
  have hN : ladHdN k.val = (Inst.ladHd k).map Fin.val := by unfold ladHdN; rw [dif_pos k.isLt]
  rcases h : Inst.ladHd k with _ | y
  · rw [h] at hN
    simp only [eP, eOval, hdU, hd0, hN, Option.map_none]
    by_cases hk : k = 1
    · rw [if_pos (by rw [hk]; rfl), if_pos hk]; try simp
    · rw [if_neg (show ¬ (k.val = 1) from fun h' => hk (Fin.ext h')), if_neg hk]; (try simp); try omega
  · rw [h] at hN
    simp only [eP, hdU, hd0, hN, Option.map_some]

theorem step_prim (i : ℕ) (hi : i < F.n) :
    (F.stgP i (by omega)).inst.HasTour ↔ (F.stgP (i + 1) hi).inst.HasTour := by
  have hpair : ∀ p q : Code, F.presXP i (p, q) → (p, q) ≠ (eOval i 0 1, eOval i 1 1) →
      p ≠ eOval i 0 1 ∧ p ≠ eOval i 1 1 ∧ q ≠ eOval i 0 1 ∧ q ≠ eOval i 1 1 := by
    rintro p q (⟨i', h1, h2, h⟩ | ⟨q', hq', h⟩) hne <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · have : i' ≠ i := fun h => hne (by rw [h])
      simp [eOval, this]
    · simp [slotArc, eSlot, portC, eOval]
  have hrd : ∀ e : Code, e ≠ eOval i 0 1 → e ≠ eOval i 1 1 →
      rdS (Ω := F.Om) (eOval i 0 1) (eOval i 1 1) (fun k => eP i k) e = e := by
    intro e h1 h2
    have : rdS (Ω := F.Om) (eOval i 0 1) (eOval i 1 1) (fun k => eP i k) e =
        if e = eOval i 0 1 then eP i 5 else if e = eOval i 1 1 then eP i 8 else e := by
      unfold rdS; congr
    rw [this, if_neg h1, if_neg h2]
  refine realizeS_iff (F.stgP i (by omega)) (F.stgP (i + 1) hi) (eOval i 0 1) (eOval i 1 1)
    (fun y => vP i y) (fun k => eP i k) ?_ ?_
    (fun h => absurd (congrArg (fun c : Code => c.2.2.1) h) (by simp [eOval])) ?_ ?_ ?_ ?_ ?_
    (fun k => F.primLad_tl i k) (fun k => F.primLad_hd i k) ?_ ?_ ?_
  · show F.presEP i (eOval i 0 1); simp [presEP, eOval, hi]
  · show F.presEP i (eOval i 1 1); simp [presEP, eOval, hi]
  · exact Or.inl ⟨i, le_rfl, hi, rfl⟩
  · intro y z h; exact Fin.ext (congrArg (fun c : Code => c.2.2.2) h)
  · intro y; show ¬ F.presVP i (vP i y); simp [presVP, vP]
  · intro y z h; exact Fin.ext (congrArg (fun c : Code => c.2.2.2) h)
  · intro k; show ¬ F.presEP i (eP i k); simp [presEP, eP]
  · intro v
    show F.presVP (i + 1) v ↔ F.presVP i v ∨ ∃ y : Fin 8, vP i y = v
    obtain ⟨k, a, b, x⟩ := v
    rcases k with _ | _ | _ | _ | _ | k
    · simp [presVP, vP]
    · simp [presVP, vP]
    · simp [presVP, vP]
    · simp [presVP, vP]
    · simp only [presVP, vP, Prod.mk.injEq, true_and]
      constructor
      · rintro ⟨h1, rfl, h3⟩
        rcases Nat.lt_or_ge a i with h4 | h4
        · exact Or.inl ⟨h4, rfl, h3⟩
        · exact Or.inr ⟨⟨x, h3⟩, by omega, rfl, rfl⟩
      · rintro (⟨h1, rfl, h3⟩ | ⟨y, h1, h2, h3⟩)
        · exact ⟨by omega, rfl, h3⟩
        · rw [← h3]; exact ⟨by omega, h2.symm, y.isLt⟩
    · rcases k with _ | k <;> simp [presVP, vP]
  · intro e
    show F.presEP (i + 1) e ↔ (F.presEP i e ∧ e ≠ eOval i 0 1 ∧ e ≠ eOval i 1 1) ∨ ∃ k : Fin 14, eP i k = e
    obtain ⟨k, a, b, x⟩ := e
    rcases k with _ | _ | _ | _ | _ | k
    · simp only [presEP, eOval, eP, ne_eq, Prod.mk.injEq, true_and]
      have hk : ¬ ∃ k : Fin 14, (4, i, 0, (k : ℕ)) = (0, a, b, x) := by
        rintro ⟨k, h⟩; simp at h
      constructor
      · rintro ⟨h1, h2, h3⟩; left; refine ⟨⟨h1, h2, ?_⟩, ?_, ?_⟩ <;> omega
      · rintro (⟨⟨h1, h2, h3⟩, h4, h5⟩ | h)
        · refine ⟨h1, h2, ?_⟩; omega
        · obtain ⟨k, h⟩ := h; exact absurd h.1 (by decide)
    · simp [presEP, eOval, eP]
    · simp [presEP, eOval, eP]
    · simp [presEP, eOval, eP]
    · show (a < i + 1 ∧ b = 0 ∧ x < 14) ↔ ((a < i ∧ b = 0 ∧ x < 14) ∧ (4, a, b, x) ≠ (0, i, 0, 1) ∧
        (4, a, b, x) ≠ (0, i, 1, 1)) ∨ ∃ k : Fin 14, (4, i, 0, (k : ℕ)) = (4, a, b, x)
      have hn1 : (4, a, b, x) ≠ (0, i, 0, 1) := by simp
      have hn2 : (4, a, b, x) ≠ (0, i, 1, 1) := by simp
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_ge a i with h4 | h4
        · exact Or.inl ⟨⟨h4, h2, h3⟩, hn1, hn2⟩
        · right; refine ⟨⟨x, h3⟩, ?_⟩; simp only [Prod.mk.injEq, true_and]
          exact ⟨by omega, h2.symm, trivial⟩
      · rintro (⟨⟨h1, h2, h3⟩, -, -⟩ | ⟨k, hk⟩)
        · exact ⟨by omega, h2, h3⟩
        · simp only [Prod.mk.injEq, true_and] at hk
          obtain ⟨h1, h2, h3⟩ := hk
          rw [← h3]; exact ⟨by omega, h2.symm, k.isLt⟩
    · rcases k with _ | k <;> simp [presEP, eP]
  · intro x y
    show F.presXP (i + 1) (x, y) ↔ ∃ p q, F.presXP i (p, q) ∧ (p, q) ≠ (eOval i 0 1, eOval i 1 1) ∧
      x = rdS (Ω := F.Om) (eOval i 0 1) (eOval i 1 1) (fun k => eP i k) p ∧
      y = rdS (Ω := F.Om) (eOval i 0 1) (eOval i 1 1) (fun k => eP i k) q
    constructor
    · intro h
      have hm : F.presXP i (x, y) := by
        rcases h with ⟨i', h1, h2, h⟩ | h
        · exact Or.inl ⟨i', by omega, h2, h⟩
        · exact Or.inr h
      have hne : (x, y) ≠ (eOval i 0 1, eOval i 1 1) := by
        intro he
        rcases h with ⟨i', h1, h2, h⟩ | ⟨q, -, h⟩ <;> rw [he] at h <;> simp only [Prod.mk.injEq] at h
        · simp only [eOval, Prod.mk.injEq] at h; omega
        · simp [slotArc, eSlot, eOval] at h
      obtain ⟨h1, h2, h3, h4⟩ := hpair x y hm hne
      exact ⟨x, y, hm, hne, (hrd x h1 h2).symm, (hrd y h3 h4).symm⟩
    · rintro ⟨p, q, hm, hne, rfl, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hpair p q hm hne
      rw [hrd p h1 h2, hrd q h3 h4]
      rcases hm with ⟨i', h5, h6, h⟩ | h
      · refine Or.inl ⟨i', ?_, h6, h⟩
        rcases Nat.lt_or_ge i i' with h7 | h7
        · omega
        · exfalso; have : i' = i := by omega
          subst this; exact hne h
      · exact Or.inr h

theorem stgP_n : (F.stgP F.n le_rfl).inst.HasTour ↔ (F.stg 0 0).inst.HasTour := by
  apply Stage.hasTour_congr
  · intro v
    show F.presVP F.n v ↔ F.presV 0 0 v
    obtain ⟨k, a, b, x⟩ := v
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [presVP, presV, ladP, doneOp]
  · intro e
    show F.presEP F.n e ↔ F.presE 0 0 e
    obtain ⟨k, a, b, x⟩ := e
    rcases k with _ | _ | _ | _ | _ | _ | _ | k
    · simp only [presEP, presE]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega, fun q h => absurd h (by omega)⟩
      · rintro ⟨h1, h2, h3, -⟩; exact ⟨h1, h2, Or.inl h3⟩
    · simp [presEP, presE]
    · simp only [presEP, presE, started, F.lastX_zero]; simp
    · simp [presEP, presE]
    · simp [presEP, presE]
    · simp [presEP, presE, ladP, doneOp]
    · simp [presEP, presE, doneOp]
    · simp [presEP, presE]
  · rintro ⟨x, y⟩
    show F.presXP F.n (x, y) ↔ F.presX 0 0 (x, y)
    have htg : ∀ q, F.tgtAt q 0 = F.portC q := by
      intro q; unfold tgtAt lastOcc maxBelow; simp
    unfold presXP presX
    rw [F.headAt_zero, htg]
    constructor
    · rintro (⟨i', h1, h2, -⟩ | ⟨q, hq, h⟩)
      · omega
      · rcases Nat.eq_zero_or_pos q with rfl | hq0
        · exact Or.inl ⟨hq, h⟩
        · exact Or.inr ⟨q, hq0, hq, by rw [h, htg]⟩
    · rintro (⟨hq, h⟩ | ⟨q, h1, h2, h⟩)
      · exact Or.inr ⟨0, hq, h⟩
      · exact Or.inr ⟨q, h2, by rw [h, htg]⟩

theorem prim_all : (F.stgP 0 (Nat.zero_le _)).inst.HasTour ↔ (F.stg 0 0).inst.HasTour := by
  have key : ∀ i (hi : i ≤ F.n), ((F.stgP 0 (Nat.zero_le _)).inst.HasTour ↔ (F.stgP i hi).inst.HasTour) := by
    intro i
    induction i with
    | zero => intro _; exact Iff.rfl
    | succ i ih => intro hi; exact (ih (by omega)).trans (F.step_prim i hi)
  exact (key F.n le_rfl).trans F.stgP_n


/-! ### the base instance as the first stage -/

def bV : F.BV → Code
  | .inl t => vVC t
  | .inr (.inl p) => vSV p
  | .inr (.inr (.inl (j, k))) => vDV j k
  | .inr (.inr (.inr (j, k))) => vEV j k

def bE : F.BE → Code
  | .inl (i, o, l) => eOval i o l
  | .inr (.inl c) => eConn c
  | .inr (.inr (.inl (j, k, t))) => eSlot j k t
  | .inr (.inr (.inr (j, k, t))) => eLoop j k t

theorem bV_pres (v : F.BV) : F.presVP 0 (F.bV v) := by
  rcases v with t | p | ⟨j, k⟩ | ⟨j, k⟩
  · simp only [bV, vVC, presVP, and_true]; have := t.isLt; omega
  · simp only [bV, vSV, presVP, NN, and_true]; have := p.isLt; omega
  · simp only [bV, vDV, presVP, and_true]; exact ⟨j.isLt, k.isLt⟩
  · simp only [bV, vEV, presVP, and_true]; exact ⟨j.isLt, k.isLt⟩

theorem bE_pres (e : F.BE) : F.presEP 0 (F.bE e) := by
  rcases e with ⟨i, o, l⟩ | c | ⟨j, k, t⟩ | ⟨j, k, t⟩
  · simp only [bE, eOval, presEP]; have := l.isLt; exact ⟨i.isLt, o.isLt, by omega⟩
  · simp only [bE, eConn, presEP, and_true]; exact c.isLt
  · simp only [bE, eSlot, presEP]; exact ⟨j.isLt, k.isLt, t.isLt⟩
  · simp only [bE, eLoop, presEP]; exact ⟨j.isLt, k.isLt, t.isLt⟩

theorem bV_inj : Function.Injective F.bV := by
  intro v w h
  rcases v with t | p | ⟨j, k⟩ | ⟨j, k⟩ <;> rcases w with t' | p' | ⟨j', k'⟩ | ⟨j', k'⟩ <;>
    simp only [bV, vVC, vSV, vDV, vEV, Prod.mk.injEq] at h <;> (try omega)
  · rw [Fin.ext h.2.1]
  · rw [Fin.ext h.2.1]
  · rw [Fin.ext h.2.1, Fin.ext h.2.2.1]
  · rw [Fin.ext h.2.1, Fin.ext h.2.2.1]

theorem bE_inj : Function.Injective F.bE := by
  intro v w h
  rcases v with ⟨i, o, l⟩ | c | ⟨j, k, t⟩ | ⟨j, k, t⟩ <;>
    rcases w with ⟨i', o', l'⟩ | c' | ⟨j', k', t'⟩ | ⟨j', k', t'⟩ <;>
    simp only [bE, eOval, eConn, eSlot, eLoop, Prod.mk.injEq] at h <;> (try omega)
  · rw [Fin.ext h.2.1, Fin.ext h.2.2.1, Fin.ext h.2.2.2]
  · rw [Fin.ext h.2.1]
  · rw [Fin.ext h.2.1, Fin.ext h.2.2.1, Fin.ext h.2.2.2]
  · rw [Fin.ext h.2.1, Fin.ext h.2.2.1, Fin.ext h.2.2.2]

theorem bV_surj (v : Code) (h : F.presVP 0 v) : ∃ w, F.bV w = v := by
  obtain ⟨k, a, b, x⟩ := v
  rcases k with _ | _ | _ | _ | _ | k <;> simp only [presVP] at h
  · obtain ⟨h1, rfl, rfl⟩ := h; exact ⟨.inl ⟨a, by omega⟩, rfl⟩
  · obtain ⟨h1, rfl, rfl⟩ := h; exact ⟨.inr (.inl ⟨a, by unfold NN at h1; omega⟩), rfl⟩
  · obtain ⟨h1, h2, rfl⟩ := h; exact ⟨.inr (.inr (.inl (⟨a, h1⟩, ⟨b, h2⟩))), rfl⟩
  · obtain ⟨h1, h2, rfl⟩ := h; exact ⟨.inr (.inr (.inr (⟨a, h1⟩, ⟨b, h2⟩))), rfl⟩
  · omega

theorem bE_surj (e : Code) (h : F.presEP 0 e) : ∃ w, F.bE w = e := by
  obtain ⟨k, a, b, x⟩ := e
  rcases k with _ | _ | _ | _ | _ | k <;> simp only [presEP] at h
  · obtain ⟨h1, h2, h3⟩ := h; exact ⟨.inl (⟨a, h1⟩, ⟨b, h2⟩, ⟨x, by omega⟩), rfl⟩
  · obtain ⟨h1, rfl, rfl⟩ := h; exact ⟨.inr (.inl ⟨a, h1⟩), rfl⟩
  · obtain ⟨h1, h2, h3⟩ := h; exact ⟨.inr (.inr (.inl (⟨a, h1⟩, ⟨b, h2⟩, ⟨x, h3⟩))), rfl⟩
  · obtain ⟨h1, h2, h3⟩ := h; exact ⟨.inr (.inr (.inr (⟨a, h1⟩, ⟨b, h2⟩, ⟨x, h3⟩))), rfl⟩
  · omega

theorem bE_tl (e : F.BE) : F.tlU (F.bE e) = F.bV (F.tl e) := by
  rcases e with ⟨i, o, l⟩ | c | ⟨j, k, t⟩ | ⟨j, k, t⟩
  · rfl
  · simp only [bE, eConn, tlU, tl0, PCNF.tl]
    by_cases hc : c = 0
    · subst hc; simp [bV]
    · rw [if_neg (show ¬ (c.val = 0) from fun h => hc (Fin.ext h)), if_neg hc]; simp [bV, Fin.last, NN]
  · simp only [bE, eSlot, tlU, tl0, PCNF.tl]
    by_cases ht : t = 3
    · subst ht; simp [bV, ev]
    · rw [if_neg (show ¬ (t.val = 3) from fun h => ht (Fin.ext h)), if_neg ht]; simp [bV, sv, pos]
  · simp only [bE, eLoop, tlU, tl0, PCNF.tl]
    by_cases ht : t = 0
    · subst ht; simp [bV, ev]
    · rw [if_neg (show ¬ (t.val = 0) from fun h => ht (Fin.ext h)), if_neg ht]; simp [bV, dv, knext]

theorem bE_hd (e : F.BE) : F.hdU (F.bE e) = F.bV (F.hd e) := by
  rcases e with ⟨i, o, l⟩ | c | ⟨j, k, t⟩ | ⟨j, k, t⟩
  · rfl
  · simp only [bE, eConn, hdU, hd0, PCNF.hd]
    by_cases hc : c = 0
    · subst hc; simp [bV]
    · rw [if_neg (show ¬ (c.val = 0) from fun h => hc (Fin.ext h)), if_neg hc]; simp [bV]
  · simp only [bE, eSlot, hdU, hd0, PCNF.hd]
    by_cases ht : t = 2
    · subst ht; simp [bV, dv]
    · rw [if_neg (show ¬ (t.val = 2) from fun h => ht (Fin.ext h)), if_neg ht]; simp [bV, sv, pos1]
  · simp only [bE, eLoop, hdU, hd0, PCNF.hd]
    by_cases ht : t = 0
    · subst ht; simp [bV, dv]
    · rw [if_neg (show ¬ (t.val = 0) from fun h => ht (Fin.ext h)), if_neg ht]; simp [bV, ev]

theorem litN_slotLine (j : Fin F.J) (k : Fin F.M) :
    F.litN (F.slotLine j k) = ((F.lit j k).1, (F.lit j k).2.val) := by
  have h1 : j.val * F.M + k.val < F.NN := by
    unfold NN; have := Nat.mul_le_mul_right F.M (show j.val + 1 ≤ F.J by omega); rw [Nat.add_mul] at this
    omega
  have h2 : F.spos (F.slotLine j k) = j.val * F.M + k.val := by unfold spos slotLine; omega
  unfold litN
  rw [dif_pos (by unfold slotLine; omega)]
  have e1 : F.spos (F.slotLine j k) / F.M = j.val := by
    rw [h2, Nat.add_comm, Nat.add_mul_div_right _ _ F.hM, Nat.div_eq_of_lt k.isLt, zero_add]
  have e2 : F.spos (F.slotLine j k) % F.M = k.val := by
    rw [h2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  simp only [e1, e2]

theorem slotLine_lt (j k : ℕ) (hj : j < F.J) (hk : k < F.M) : F.slotLine j k < F.NN := by
  have : j * F.M + k < F.NN := by
    unfold NN; have := Nat.mul_le_mul_right F.M (show j + 1 ≤ F.J by omega); rw [Nat.add_mul] at this
    omega
  unfold slotLine; omega

theorem bE_port (j : Fin F.J) (k : Fin F.M) : F.bE (F.port j k) = F.portC (F.slotLine j k) := by
  simp only [bE, port, oval, portC, F.litN_slotLine]
  split_ifs <;> rfl

theorem bE_XL (a b : F.BE) : (a, b) ∈ F.XL ↔ F.presXP 0 (F.bE a, F.bE b) := by
  unfold XL presXP
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_flatMap,
    Prod.mk.injEq]
  constructor
  · rintro (⟨i, h1, h2⟩ | ⟨j, k, h1, h2⟩)
    · left; exact ⟨i, Nat.zero_le _, i.isLt, by rw [← h1]; rfl, by rw [← h2]; rfl⟩
    · right
      refine ⟨F.slotLine j k, F.slotLine_lt j k j.isLt k.isLt, ?_, ?_⟩
      · rw [← h1]; exact (F.slotArc_of_line j k j.isLt k.isLt).symm
      · rw [← h2]; exact F.bE_port j k
  · rintro (⟨i', -, hi', h1, h2⟩ | ⟨q, hq, h1, h2⟩)
    · left
      exact ⟨⟨i', hi'⟩, F.bE_inj (h1.trans rfl).symm, F.bE_inj (h2.trans rfl).symm⟩
    · right
      have hj := F.spos_div_lt q hq
      have hk := Nat.mod_lt (F.spos q) F.hM
      have hl : F.slotLine (F.spos q / F.M) (F.spos q % F.M) = q := F.slotLine_spos q hq
      refine ⟨⟨_, hj⟩, ⟨_, hk⟩, F.bE_inj (h1.trans rfl).symm, F.bE_inj ?_⟩
      rw [h2, F.bE_port]; simp only; rw [hl]

theorem base_stgP : F.base.HasTour ↔ (F.stgP 0 (Nat.zero_le _)).inst.HasTour := by
  let fV : F.BV → (F.stgP 0 (Nat.zero_le _)).inst.V := fun v => ⟨F.bV v, F.bV_pres v⟩
  let fE : F.BE → (F.stgP 0 (Nat.zero_le _)).inst.E := fun e => ⟨F.bE e, F.bE_pres e⟩
  have hfV : Function.Bijective fV := ⟨fun v w h => F.bV_inj (congrArg Subtype.val h),
    fun ⟨v, hv⟩ => by obtain ⟨w, hw⟩ := F.bV_surj v hv; exact ⟨w, Subtype.ext hw⟩⟩
  have hfE : Function.Bijective fE := ⟨fun v w h => F.bE_inj (congrArg Subtype.val h),
    fun ⟨v, hv⟩ => by obtain ⟨w, hw⟩ := F.bE_surj v hv; exact ⟨w, Subtype.ext hw⟩⟩
  refine Inst.hasTour_iso F.base _ (Equiv.ofBijective fV hfV) (Equiv.ofBijective fE hfE)
    (fun e => Subtype.ext (F.bE_tl e)) (fun e => Subtype.ext (F.bE_hd e)) (fun a b => ?_)
  rw [Stage.mem_X]
  exact F.bE_XL a b

/-- **The tower.** The base instance has a tour iff the final stage does. -/
theorem base_final : F.base.HasTour ↔ (F.stg F.NN 0).inst.HasTour :=
  F.base_stgP.trans (F.prim_all.trans F.stg_all)

end PCNF
end PlanarHC


/-- marker for part 2 of the planar Hamiltonian cycle reduction -/
def PlanarHC_part2 : Unit := ()


