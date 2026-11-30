-- Prove2me | Definitions.hex_00.hex_5a.Def_SubsetSumPartialMatch_SubsetSum_TOPLib_D
-- name    : SubsetSumPartialMatch_SubsetSum_TOPLib_D
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:01:51.715268+00:00
-- url     : https://prove2.me/theorems/005ae513-ce78-4ee2-bbf8-e35f5e035672
-- title:
--   Phases of the Theorem 2.2 algorithm: setup, input copy, preprocessing call, decision, coin reading
-- statement:
--   Library part D for the composition of Theorem 2.2.
--
--   It specifies the first phases of the randomized algorithm as cost-bounded triples:
--
--   1. constant registers;
--   2. copying the input into a frame;
--   3. calling the deterministic preprocessing program;
--   4. deciding between *final answer* and *continue* $[2,u,A,B]$;
--   5. reading $2u\cdot AB$ random bits.
--
--   **Formalization Note** All statements are proved.
-- source:
--   Infrastructure for the proof of Theorem 2.2 (pp. 10-15) of the mission source paper; RAM model of Def_SubsetSumPartialMatch_SubsetSum_RAM

import Mathlib
import Definitions.hex_71.hex_e2.Def_SubsetSumPartialMatch_SubsetSum_TOPLib_C


namespace SubsetSumPartialMatch.SubsetSum
namespace TOP

/-! ## The main VM program: constant registers -/

def kregList : List ℕ := [10, 11, 12, 13, 14, 45, 46, 43, 51, 15, 48, 49, 41, 44]

def Kregs (L : ℕ) (σ : St) : Prop :=
  σ 1 10 = L ∧ σ 1 11 = 1 ∧ σ 1 12 = 2 ∧ σ 1 13 = 3 ∧ σ 1 14 = 4 ∧ σ 1 45 = 5 ∧ σ 1 46 = 6 ∧
  σ 1 43 = 7 ∧ σ 1 51 = 9 ∧ σ 1 15 = 8 * (L : ℤ) - 1 ∧ σ 1 48 = (L : ℤ) + 1 ∧
  σ 1 49 = (L : ℤ) + 2 ∧ σ 1 41 = (L : ℤ) + 3 ∧ σ 1 44 = 0

theorem Kregs.agr {L : ℕ} {σ σ' : St} {E : List ℕ} (h : Kregs L σ) (hA : RAgr σ σ' E)
    (hE : ∀ r ∈ kregList, r ∉ E) : Kregs L σ' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h
  have g : ∀ r ∈ kregList, σ' 1 r = σ 1 r := fun r hr => hA r (hE r hr)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [g _ (by simp [kregList])]; assumption)

theorem Kregs.upd {L : ℕ} {σ : St} (h : Kregs L σ) {r : ℕ} (hr : r ∉ kregList) (v : ℤ) :
    Kregs L (vupd σ 1 r v) :=
  h.agr (E := [r]) (fun x hx => by rw [vupd_reg_ne]; simpa using hx)
    (fun x hx h' => by simp at h'; subst h'; exact hr hx)

theorem Kregs.updF {L : ℕ} {σ : St} (h : Kregs L σ) {t : ℕ} (ht : t ≠ 1) (i : ℕ) (v : ℤ) :
    Kregs L (vupd σ t i v) :=
  h.agr (E := []) (fun x _ => vupd_ne_t _ _ _ _ _ _ (Ne.symm ht)) (fun _ _ h' => by simp at h')

theorem Kregs.reg {L : ℕ} {σ : St} (h : Kregs L σ) :
    σ 1 10 = L ∧ σ 1 11 = 1 ∧ σ 1 12 = 2 ∧ σ 1 13 = 3 ∧ σ 1 14 = 4 ∧ σ 1 45 = 5 ∧ σ 1 46 = 6 ∧
    σ 1 43 = 7 ∧ σ 1 51 = 9 ∧ σ 1 15 = 8 * (L : ℤ) - 1 ∧ σ 1 48 = (L : ℤ) + 1 ∧
    σ 1 49 = (L : ℤ) + 2 ∧ σ 1 41 = (L : ℤ) + 3 ∧ σ 1 44 = 0 := h

/-! ## Phase 0: constants -/

def setupR : List Op := [.set 11 1, .set 12 2, .set 13 3, .set 14 4, .set 45 5, .set 46 6,
  .set 43 7, .set 51 9, .set 40 8, .mul 15 40 10, .sub 15 15 11, .add 48 10 11, .add 49 48 11,
  .add 41 49 11]

def setupOps : List Op := setupR ++ [.wr 45 44 11, .wr 12 44 10]

section Phases
variable {K : ℕ} {low : ℕ → ℤ} {ω : ℕ → Bool}

theorem VT_setup (L V Wb : ℕ) (hL : 2 ≤ L) (hK : 100 ≤ K) (hV : 8 * L + 8 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) :
    VT K low ω (opsB setupOps)
      (fun σ => σ 1 10 = L ∧ σ 1 44 = 0 ∧ ∀ t, t ≠ 1 → ∀ i, σ t i = 0)
      (fun _ σ' => Kregs L σ' ∧ σ' 2 0 = L ∧ σ' 5 0 = 1 ∧
        ∀ t i, t ≠ 1 → ¬ (t = 2 ∧ i = 0) → ¬ (t = 5 ∧ i = 0) → σ' t i = 0)
      (fun _ => 16 * U K Wb) := by
  refine (VT_ops (K := K) (low := low) (ω := ω) Wb setupOps (by decide)).conseq ?_ ?_
    (fun _ _ => by norm_num [setupOps, setupR])
  · rintro σ ⟨h10, h44, _⟩
    simp only [setupOps, setupR, List.cons_append, List.nil_append, okOps, Op.sem, Op.ok, vupd_apply]
    norm_num [h10, h44]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [and_assoc]) <;> (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;>
      (try refine ⟨?_, ?_⟩) <;>
      first | omega | exact wl_le (by simp; omega) hVW | exact wl_le (by omega) hVW
  · rintro σ σ' ⟨h10, h44, h0⟩ rfl
    rw [setupOps, runOps_append]
    have hY : Kregs L (runOps low setupR σ) := by
      simp only [Kregs, setupR, runOps, Op.sem, vupd_apply]
      norm_num [h10, h44]
      constructor <;> ring
    have hF : ∀ t i, t ≠ 1 → runOps low setupR σ t i = 0 := fun t i ht => by
      rw [runOps_frame low setupR (by decide) σ ht i]; exact h0 t ht i
    obtain ⟨y10, y11, y12, -, -, y45, -, -, -, -, -, -, -, y44⟩ := hY.reg
    generalize runOps low setupR σ = Y at hY hF y10 y11 y12 y45 y44
    have e : runOps low [.wr 45 44 11, .wr 12 44 10] Y = vupd (vupd Y 5 0 1) 2 0 L := by
      simp only [runOps, Op.sem, vupd_ne_t _ _ _ _ _ _ (show (1 : ℕ) ≠ 5 by decide), y10, y11,
        y12, y45, y44, Int.reduceToNat]
    rw [e]
    refine ⟨(hY.updF (by decide) _ _).updF (by decide) _ _, by simp [vupd_apply],
      by simp [vupd_apply], fun t i ht h2 h5 => ?_⟩
    rw [vupd_apply, vupd_apply, if_neg h2, if_neg h5]; exact hF t i ht


/-! ## Phase 1: the input into frame 2 -/

def inA : List Op := [.set 21 1, .set 22 9]
def inB : List Op := [.add 22 10 44]
def P_in : Block := (((opsB inA).seq (pcopy 15)).seq (opsB inB)).seq (pcopy 44)

theorem VT_in (inp : List ℤ) (V Wb : ℕ) (hL : 2 ≤ inp.length) (hK : 8 * inp.length + 20 ≤ K)
    (hlowA : ∀ k, 1 ≤ k → k ≤ 9 → low (8 * inp.length - 1 + k) = initMem inp k)
    (hlowB : ∀ k, 10 ≤ k → k < 10 + inp.length → low k = initMem inp k)
    (hinp : ∀ k, (initMem inp k).natAbs ≤ V)
    (hV : 8 * inp.length + 20 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) :
    VT K low ω P_in
      (fun σ => Kregs inp.length σ ∧ σ 2 0 = inp.length ∧ ∀ i, i ≠ 0 → σ 2 i = 0)
      (fun σ σ' => Kregs inp.length σ' ∧ (∀ i, σ' 2 i = initMem inp i) ∧
        ∀ t i, t ≠ 1 → t ≠ 2 → σ' t i = σ t i)
      (fun _ => (inp.length + 9) * (3 * U K Wb + oFor K Wb) + 4 * oFor K Wb + 3 * U K Wb) := by
  set L := inp.length with hLdef
  have hU := U_nonneg (K := K) Wb
  have hoF : 0 ≤ oFor K Wb := by unfold oFor; positivity
  -- step a
  have ha := (VT_ops (K := K) (low := low) (ω := ω) Wb inA (by decide)).strengthen
    (fun σ => Kregs L σ ∧ σ 2 0 = L ∧ ∀ i, i ≠ 0 → σ 2 i = 0) (fun σ _ => by
      simp only [inA, okOps, Op.ok]; refine ⟨wl_le (by simp; omega) hVW, wl_le (by simp; omega) hVW, trivial⟩)
  -- step p15
  have hp1 := (VT_pcopy (K := K) (low := low) (ω := ω) 15 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 2 (8 * L - 1) 1 9 V Wb (by norm_num) (by omega)
    (fun i h1 h2 => ⟨by omega, by omega, by rw [hlowA i h1 (by omega)]; exact hinp i⟩)
    (by omega) (by omega) hVW)
  have hs1 := VT_seq ha hp1 (fun σ σ' hP e => by
    rw [e.2]; obtain ⟨hk, _⟩ := hP
    simp only [inA, runOps, Op.sem]
    obtain ⟨k10, k11, k12, -, -, -, -, -, -, k15, -⟩ := hk
    simp only [vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 21 by decide),
      vupd_reg_ne _ _ _ _ (show (15 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (15 : ℕ) ≠ 21 by decide),
      vupd_reg_ne _ _ _ _ (show (21 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 21 by decide), vupd_same, k12, k11, k15]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial | (push_cast; omega) | norm_num)
    (fun _ => 2 * U K Wb + (9 * (3 * U K Wb + oFor K Wb) + 2 * oFor K Wb))
    (fun _ _ _ _ => by simp only [inA, List.length_cons, List.length_nil]; push_cast; linarith)
  have hs1' := hs1.conseq (fun σ h => h) (Q' := fun σ σ' => Kregs L σ' ∧ σ' 1 21 = 10 ∧
      (∀ i, 1 ≤ i → i < 10 → σ' 2 i = initMem inp i) ∧ σ' 2 0 = L ∧
      (∀ i, 10 ≤ i → σ' 2 i = 0) ∧
      (∀ t i, t ≠ 1 → t ≠ 2 → σ' t i = σ t i)) (by
    rintro σ σ'' hP ⟨σ', ⟨-, e⟩, hcp, hfr, hag, h21, -⟩
    subst e
    obtain ⟨hk, h20, h2z⟩ := hP
    have hk' : Kregs L (runOps low inA σ) := (hk.upd (by decide) _).upd (by decide) _
    refine ⟨hk'.agr hag (by decide), by rw [h21]; norm_num, fun i h1 h2 => ?_, ?_, fun i hi => ?_,
      fun t i ht ht2 => ?_⟩
    · rw [hcp i h1 (by omega), ← hlowA i h1 (by omega)]
    · rw [hfr 2 0 (by decide) (by omega)]
      rw [runOps_frame low inA (by decide) σ (by decide)]; exact h20
    · rw [hfr 2 i (by decide) (by omega), runOps_frame low inA (by decide) σ (by decide)]
      exact h2z i (by omega)
    · rw [hfr t i ht (by omega), runOps_frame low inA (by decide) σ ht])
    (fun _ _ => le_rfl)
  -- step b
  have hb := (VT_ops (K := K) (low := low) (ω := ω) Wb inB (by decide))
  have hs2 := VT_seq hs1' hb (fun σ σ' _ h => by
    obtain ⟨⟨k10, -, -, -, -, -, -, -, -, -, -, -, -, k44⟩, -⟩ := h
    simp only [inB, okOps, Op.ok, k10, k44]
    exact ⟨⟨wl_le (by simp; omega) hVW, wl_le (by simp) hVW⟩, trivial⟩)
    (fun _ => 2 * U K Wb + (9 * (3 * U K Wb + oFor K Wb) + 2 * oFor K Wb) + U K Wb)
    (fun _ _ _ _ => by simp only [inB, List.length_cons, List.length_nil]; push_cast; linarith)
  -- step p44
  have hp2 := (VT_pcopy (K := K) (low := low) (ω := ω) 44 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 2 0 10 L V Wb (by norm_num) (by omega)
    (fun i h1 h2 => ⟨by omega, by omega, by rw [Nat.zero_add, hlowB i h1 (by omega)]; exact hinp i⟩)
    (by omega) (by omega) hVW)
  have hs3 := VT_seq hs2 hp2 (fun σ σ'' _ h => by
    obtain ⟨σ', ⟨hk, h21, -⟩, e⟩ := h
    subst e
    obtain ⟨k10, k11, k12, -, -, -, -, -, -, -, -, -, -, k44⟩ := hk
    simp only [inB, runOps, Op.sem, vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (44 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (21 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 22 by decide), vupd_same, k10, k11, k12, k44, h21]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial | (push_cast; omega) | norm_num)
    (fun _ => (L + 9) * (3 * U K Wb + oFor K Wb) + 4 * oFor K Wb + 3 * U K Wb)
    (fun _ _ _ _ => by push_cast; nlinarith)
  refine hs3.conseq (fun σ h => h) ?_ (fun _ _ => le_rfl)
  rintro σ σ''' hP ⟨σ'', ⟨σ', ⟨hk, h21, hA, h20, hB, hfr⟩, e⟩, hcp, hfr2, hag, -, -⟩
  subst e
  have hk' : Kregs L (runOps low inB σ') := hk.upd (by decide) _
  refine ⟨hk'.agr hag (by decide), fun i => ?_, fun t i ht ht2 => ?_⟩
  · rcases Nat.lt_or_ge i 10 with hi | hi
    · rw [hfr2 2 i (by decide) (by omega), runOps_frame low inB (by decide) σ' (by decide)]
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; rw [h20]; rfl
      · exact hA i h0 hi
    · rcases Nat.lt_or_ge i (10 + L) with hi2 | hi2
      · rw [hcp i hi (by omega), Nat.zero_add, hlowB i hi hi2]
      · rw [hfr2 2 i (by decide) (by omega), runOps_frame low inB (by decide) σ' (by decide),
          hB i hi]
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        show (0 : ℤ) = inp.getD j 0
        rw [List.getD_eq_default _ _ (by omega)]
  · rw [hfr2 t i ht (by omega), runOps_frame low inB (by decide) σ' ht, hfr t i ht ht2]


/-! ## Phase 2: copy the input to frame 3 and run the preprocessing -/

def preA : List Op := [.set 21 0, .add 22 48 44]
def P_pre (Q : Program) : Block := ((opsB preA).seq (fcopy 12 13 21 22 23 11)).seq (vCall Q 13)

theorem VT_pre_call (inp : List ℤ) (V Wb : ℕ) (hL : 2 ≤ inp.length) (hK : 8 * inp.length + 20 ≤ K)
    (hinp : ∀ k, (initMem inp k).natAbs ≤ V)
    (hV : 8 * inp.length + 20 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb)
    {Q : Program} (hQ : Deterministic Q) {out : List ℤ} {T : ℝ}
    (ho : Outputs Q blankTape inp out) (hct : CostWithin Q blankTape inp T) :
    VT K low ω (P_pre Q)
      (fun σ => Kregs inp.length σ ∧ (∀ i, σ 2 i = initMem inp i) ∧ ∀ i, σ 3 i = 0)
      (fun σ σ' => Kregs inp.length σ' ∧ (∀ i, σ' 2 i = initMem inp i) ∧
        outputOf ⟨0, σ' 3, 0, 0⟩ = out ∧ ∀ t i, t ≠ 1 → t ≠ 3 → σ' t i = σ t i)
      (fun _ => 2 * U K Wb + ((inp.length + 1) * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
        (3 * Pc K (wordLen (3 : ℤ)) + 200 * (2 * wordLen (K : ℤ) + 20) * T)) := by
  set L := inp.length with hLdef
  have hU := U_nonneg (K := K) Wb
  have hoF : 0 ≤ oFor K Wb := by unfold oFor; positivity
  have ha := (VT_ops (K := K) (low := low) (ω := ω) Wb preA (by decide)).strengthen
    (fun σ => Kregs L σ ∧ (∀ i, σ 2 i = initMem inp i) ∧ ∀ i, σ 3 i = 0) (fun σ ⟨hk, _⟩ => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, k48, -, -, k44⟩ := hk
      simp only [preA, okOps, Op.ok, Op.sem, vupd_reg_ne _ _ _ _ (show (48 : ℕ) ≠ 21 by decide),
        vupd_reg_ne _ _ _ _ (show (44 : ℕ) ≠ 21 by decide), k48, k44]
      exact ⟨wl_le (by simp) hVW, ⟨wl_le (by omega) hVW, wl_le (by simp) hVW⟩, trivial⟩)
  have hfc := VT_fcopy (K := K) (low := low) (ω := ω) (rs := 12) (rd := 13) (rC := 21) (rR := 22)
    (rV := 23) (r1 := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 2 3 0 (L + 1) Wb (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    ⟨wl_le (by simp; omega) hVW, wl_le (by simp; omega) hVW, wl_le (by simp; omega) hVW⟩
  have hs1 := VT_seq ha hfc (fun σ σ' hP e => by
    rw [e.2]; obtain ⟨hk, h2, _⟩ := hP
    obtain ⟨-, k11, k12, k13, -, -, -, -, -, -, k48, -, -, k44⟩ := hk
    simp only [preA, runOps, Op.sem, vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 21 by decide),
      vupd_reg_ne _ _ _ _ (show (13 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (13 : ℕ) ≠ 21 by decide),
      vupd_reg_ne _ _ _ _ (show (21 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (48 : ℕ) ≠ 21 by decide),
      vupd_reg_ne _ _ _ _ (show (44 : ℕ) ≠ 21 by decide),
      vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 21 by decide), vupd_same, k12, k11, k13, k48, k44]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun i _ _ => ?_⟩ <;> try first | rfl | trivial | (push_cast; ring) | norm_num
    rw [vupd_ne_t _ _ _ _ _ _ (by decide), vupd_ne_t _ _ _ _ _ _ (by decide), h2]
    exact wl_le (hinp i) hVW)
    (fun _ => 2 * U K Wb + ((L + 1) * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb))
    (fun _ _ _ _ => by simp only [preA, List.length_cons, List.length_nil]; push_cast; linarith)
  have hs1' := hs1.conseq (fun σ h => h) (Q' := fun σ σ' => Kregs L σ' ∧
      (∀ i, σ' 2 i = initMem inp i) ∧ (∀ i, σ' 3 i = initMem inp i) ∧
      (∀ t i, t ≠ 1 → t ≠ 3 → σ' t i = σ t i)) (by
    rintro σ σ'' hP ⟨σ', ⟨-, e⟩, hcp, hfr, hag, -, -⟩
    subst e
    obtain ⟨hk, h2, h3⟩ := hP
    have hk' : Kregs L (runOps low preA σ) := (hk.upd (by decide) _).upd (by decide) _
    have f2 : ∀ i, runOps low preA σ 2 i = initMem inp i := fun i => by
      rw [runOps_frame low preA (by decide) σ (by decide), h2]
    refine ⟨hk'.agr hag (by decide), fun i => ?_, fun i => ?_, fun t i ht ht3 => ?_⟩
    · rw [hfr 2 i (by decide) (by omega), f2]
    · rcases Nat.lt_or_ge i (L + 1) with hi | hi
      · rw [hcp i (by omega) (by omega), f2]
      · rw [hfr 3 i (by decide) (by omega), runOps_frame low preA (by decide) σ (by decide), h3]
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        show (0 : ℤ) = inp.getD j 0
        rw [List.getD_eq_default _ _ (by omega)]
    · rw [hfr t i ht (by omega), runOps_frame low preA (by decide) σ ht])
    (fun _ _ => le_rfl)
  have hc := VT_call (K := K) (low := low) (ω := ω) hQ ho hct (rg := 13) (by norm_num)
  have hs2 := VT_seq hs1' hc (fun σ σ' _ ⟨hk, _, h3, _⟩ => by
    rw [hk.reg.2.2.2.1]
    refine ⟨by norm_num, by push_cast; omega, fun i => ?_⟩
    simpa using h3 i)
    (fun _ => 2 * U K Wb + ((L + 1) * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
        (3 * Pc K (wordLen (3 : ℤ)) + 200 * (2 * wordLen (K : ℤ) + 20) * T))
    (fun σ σ' _ ⟨hk, _⟩ => by rw [hk.reg.2.2.2.1])
  refine hs2.conseq (fun σ h => h) ?_ (fun _ _ => le_rfl)
  rintro σ σ'' hP ⟨σ', ⟨hk, h2, _, hfr⟩, qm, e, hout⟩
  rw [hk.reg.2.2.2.1] at e
  simp only [Int.reduceToNat] at e
  subst e
  have hk' : Kregs L (Function.update σ' 3 qm) :=
    hk.agr (E := []) (fun x _ => by rw [Function.update_of_ne (by decide)]) (by decide)
  refine ⟨hk', fun i => ?_, by rw [Function.update_self]; exact hout, fun t i ht ht3 => ?_⟩
  · rw [Function.update_of_ne (by decide)]; exact h2 i
  · rw [Function.update_of_ne ht3]; exact hfr t i ht ht3


/-! ## Phase 3: decide between `continue` and a final answer of the preprocessing -/

theorem outputOf_frame {f : ℕ → ℤ} {out : List ℤ} (h : outputOf ⟨0, f, 0, 0⟩ = out)
    (hne : out ≠ []) : f 0 = out.length ∧ ∀ i (hi : i < out.length), f (i + 1) = out[i] := by
  unfold outputOf at h
  have hlen : (f 0).toNat = out.length := by rw [← h]; simp
  have h0 : f 0 = out.length := by
    have : 0 < out.length := List.length_pos_iff.mpr hne
    omega
  refine ⟨h0, fun i hi => ?_⟩
  subst h
  simp

def decA : List Op := [.rd 39 13 11, .sub 40 39 11]
def contOps : List Op := [.set 40 2, .rd 16 13 40, .set 40 4, .rd 17 13 40, .set 40 3,
  .rd 18 13 40, .mul 18 18 17, .add 42 16 16, .mul 19 42 18, .add 20 45 44]
def finOps : List Op := [.set 16 0, .set 17 1, .set 18 0, .set 19 0, .set 42 0, .add 20 13 44]
def P_dec : Block := (opsB decA).seq (vIte 40 (opsB contOps) (opsB finOps))

def decRegs (cont : Prop) [Decidable cont] (u A B : ℕ) (σ : St) : Prop :=
  σ 1 16 = (if cont then (u : ℤ) else 0) ∧ σ 1 17 = (if cont then (B : ℤ) else 1) ∧
  σ 1 18 = (if cont then (A : ℤ) * B else 0) ∧ σ 1 42 = (if cont then 2 * (u : ℤ) else 0) ∧
  σ 1 19 = (if cont then 2 * (u : ℤ) * (A * B) else 0) ∧ σ 1 20 = (if cont then 5 else 3)

theorem VT_dec (L u A B V Wb : ℕ) (out : List ℤ) (hK : 100 ≤ K)
    (hshape : out = [0] ∨ (∃ rest, out = 1 :: rest) ∨ out = [2, (u : ℤ), (A : ℤ), (B : ℤ)])
    (hcV : 2 * u * (A * B) + 2 * u + A * B + A + B + 10 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hW : 10 ≤ Wb) :
    VT K low ω P_dec
      (fun σ => Kregs L σ ∧ outputOf ⟨0, σ 3, 0, 0⟩ = out)
      (fun σ σ' => Kregs L σ' ∧ decRegs (out = [2, (u : ℤ), (A : ℤ), (B : ℤ)]) u A B σ' ∧
        ∀ t i, t ≠ 1 → σ' t i = σ t i)
      (fun _ => 2 * U K Wb + (5 * Pc K Wb + 10 * U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hwl : ∀ x : ℤ, x.natAbs ≤ V → wordLen x ≤ Wb := fun x hx => wl_le hx hVW
  have hne : out ≠ [] := by rcases hshape with h | ⟨r, h⟩ | h <;> rw [h] <;> simp
  have v1 : 2 * u * (A * B) ≤ V := by omega
  have v2 : 2 * u ≤ V := by omega
  have v3 : A * B ≤ V := by omega
  have v4 : A ≤ V := by omega
  have v5 : B ≤ V := by omega
  have v6 : 10 ≤ V := by omega
  have v7 : u ≤ V := by omega
  let M : St → Prop := fun σ => Kregs L σ ∧ outputOf ⟨0, σ 3, 0, 0⟩ = out ∧ σ 1 40 = σ 3 1 - 1
  have hmark : ∀ σ : St, outputOf ⟨0, σ 3, 0, 0⟩ = out →
      (0 < σ 3 1 - 1 ↔ out = [2, (u : ℤ), (A : ℤ), (B : ℤ)]) ∧ (σ 3 1).natAbs ≤ 2 := by
    intro σ ho
    obtain ⟨-, hi⟩ := outputOf_frame ho hne
    have h1 := hi 0 (List.length_pos_iff.mpr hne)
    rcases hshape with h | ⟨r, h⟩ | h <;> subst h <;> simp at h1 <;> rw [h1] <;> simp
  have ha := (VT_ops (K := K) (low := low) (ω := ω) Wb decA (by decide)).strengthen
    (fun σ => Kregs L σ ∧ outputOf ⟨0, σ 3, 0, 0⟩ = out) (fun σ ⟨hk, ho⟩ => by
      obtain ⟨-, k11, -, k13, -⟩ := hk
      simp only [decA, okOps, Op.ok, Op.sem, vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 39 by decide),
        vupd_same, vupd_ne_t _ _ _ _ _ _ (show (3 : ℕ) ≠ 1 by decide), k11, k13]
      simp only [Int.reduceToNat]
      refine ⟨⟨by norm_num, by omega, by norm_num, hwl _ (by simp; omega), hwl _ (by simp; omega),
        hwl _ (by have := (hmark σ ho).2; omega)⟩, ⟨hwl _ (by have := (hmark σ ho).2; omega),
        hwl _ (by simp; omega)⟩, trivial⟩)
  have hcont := (VT_ops (K := K) (low := low) (ω := ω) Wb contOps (by decide)).strengthen
    (fun σ => M σ ∧ 0 < σ 1 40) (fun σ ⟨⟨hk, ho, h40⟩, hpos⟩ => by
      have hc : out = [2, (u : ℤ), (A : ℤ), (B : ℤ)] := (hmark σ ho).1.mp (h40 ▸ hpos)
      obtain ⟨-, hi⟩ := outputOf_frame ho hne
      have f2 : σ 3 2 = u := by have := hi 1 (by rw [hc]; simp); rw [this]; simp [hc]
      have f3 : σ 3 3 = A := by have := hi 2 (by rw [hc]; simp); rw [this]; simp [hc]
      have f4 : σ 3 4 = B := by have := hi 3 (by rw [hc]; simp); rw [this]; simp [hc]
      obtain ⟨-, k11, -, k13, -, k45, -, -, -, -, -, -, -, k44⟩ := hk
      simp only [contOps, okOps, Op.ok, Op.sem, vupd_reg_ne, vupd_same, vupd_ne_t _ _ _ _ _ _
        (show (3 : ℕ) ≠ 1 by decide), k11, k13, k45, k44, ne_eq, OfNat.ofNat_ne_one,
        not_false_eq_true, Nat.reduceEqDiff, Int.reduceToNat, f2, f3, f4]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
        (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;>
        (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;>
        first | (norm_num; done) | omega | (apply hwl; omega) | (apply hwl; simp [Int.natAbs_mul]; done) | (apply hwl; simp [Int.natAbs_mul] <;> omega))
  have hfin := (VT_ops (K := K) (low := low) (ω := ω) Wb finOps (by decide)).strengthen
    (fun σ => M σ ∧ σ 1 40 ≤ 0) (fun σ ⟨⟨hk, _, _⟩, _⟩ => by
      obtain ⟨-, -, -, k13, -, -, -, -, -, -, -, -, -, k44⟩ := hk
      simp only [finOps, okOps, Op.ok, Op.sem, vupd_reg_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, k13, k44]
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, trivial⟩ <;> exact hwl _ (by simp <;> omega))
  have hite := VT_ite (K := K) (low := low) (ω := ω) (r := 40) (by norm_num) hcont hfin
    (P := M) (fun σ h h' => ⟨h, h'⟩) (fun σ h h' => ⟨h, h'⟩)
  have hs := VT_seq ha hite (fun σ σ' hP e => by
    rw [e.2]
    obtain ⟨hk, ho⟩ := hP
    have hk' := hk
    obtain ⟨-, k11, -, k13, -⟩ := hk'
    have f3 : runOps low decA σ 3 = σ 3 := funext fun i =>
      runOps_frame low decA (by decide) σ (by decide) i
    refine ⟨(hk.upd (by decide) _).upd (by decide) _, by rw [f3]; exact ho, ?_⟩
    rw [f3]
    simp only [decA, runOps, Op.sem, vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 39 by decide),
      vupd_same, vupd_ne_t _ _ _ _ _ _ (show (3 : ℕ) ≠ 1 by decide), k11, k13, Int.reduceToNat])
    (fun _ => 2 * U K Wb + (5 * Pc K Wb + 10 * U K Wb)) (fun σ σ' hP e => by
      obtain ⟨hk, ho⟩ := hP
      have hm := (hmark σ ho).2
      rw [e.2]
      have h40 : (runOps low decA σ) 1 40 = σ 3 1 - 1 := by
        obtain ⟨-, k11, -, k13, -⟩ := hk
        simp only [decA, runOps, Op.sem, vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 39 by decide),
          vupd_same, vupd_ne_t _ _ _ _ _ _ (show (3 : ℕ) ≠ 1 by decide), k11, k13, Int.reduceToNat]
      rw [h40]
      have hw40 : wordLen (σ 3 1 - 1) ≤ Wb := hwl _ (by omega)
      have hP5 : (5 * Pc K (wordLen (σ 3 1 - 1)) : ℝ) ≤ 5 * Pc K Wb := by
        have := Nat.cast_le (α := ℝ) |>.mpr (Pc_mono (K := K) hw40); linarith
      have hite : (if 0 < σ 3 1 - 1 then (contOps.length : ℝ) * U K Wb
          else (finOps.length : ℝ) * U K Wb) ≤ 10 * U K Wb := by
        split_ifs <;> simp [contOps, finOps] <;> linarith
      simp only [decA, List.length_cons, List.length_nil] at *
      push_cast at *
      linarith)
  refine hs.conseq (fun σ h => h) ?_ (fun _ _ => le_rfl)
  rintro σ σ'' hP ⟨σ', ⟨-, e⟩, hbr⟩
  subst e
  obtain ⟨hk, ho⟩ := hP
  have f3 : ∀ i, runOps low decA σ 3 i = σ 3 i := fun i =>
    runOps_frame low decA (by decide) σ (by decide) i
  have hk1 : Kregs L (runOps low decA σ) := (hk.upd (by decide) _).upd (by decide) _
  rcases hbr with ⟨hpos, ⟨⟨_, ho', h40⟩, _⟩, rfl⟩ | ⟨hneg, ⟨⟨_, ho', h40⟩, _⟩, rfl⟩
  · have hc : out = [2, (u : ℤ), (A : ℤ), (B : ℤ)] := (hmark _ ho').1.mp (h40 ▸ hpos)
    obtain ⟨-, hi⟩ := outputOf_frame ho hne
    have g2 : σ 3 2 = u := by have := hi 1 (by rw [hc]; simp); rw [this]; simp [hc]
    have g3 : σ 3 3 = A := by have := hi 2 (by rw [hc]; simp); rw [this]; simp [hc]
    have g4 : σ 3 4 = B := by have := hi 3 (by rw [hc]; simp); rw [this]; simp [hc]
    have hk2 := hk1
    obtain ⟨-, k11, -, k13, -, k45, -, -, -, -, -, -, -, k44⟩ := hk2
    refine ⟨hk1.agr (E := [40, 16, 17, 18, 42, 19, 20]) (fun x hx => ?_) (by decide), ?_,
      fun t i ht => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp only [contOps, runOps, Op.sem, vupd_reg_ne _ _ _ _ hx.2.2.2.2.2.2,
        vupd_reg_ne _ _ _ _ hx.2.2.2.2.2.1, vupd_reg_ne _ _ _ _ hx.2.2.2.2.1,
        vupd_reg_ne _ _ _ _ hx.2.2.2.1, vupd_reg_ne _ _ _ _ hx.2.2.1, vupd_reg_ne _ _ _ _ hx.2.1,
        vupd_reg_ne _ _ _ _ hx.1]
    · simp only [decRegs, if_pos hc]
      simp only [contOps, runOps, Op.sem, vupd_reg_ne, vupd_same, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, vupd_ne_t _ _ _ _ _ _ (show (3 : ℕ) ≠ 1 by decide), k11, k13, k45, k44,
        Int.reduceToNat, f3, g2, g3, g4]
      exact ⟨trivial, trivial, trivial, by ring, by ring, by norm_num⟩
    · rw [runOps_frame low contOps (by decide) _ ht, runOps_frame low decA (by decide) _ ht]
  · have hc : ¬ out = [2, (u : ℤ), (A : ℤ), (B : ℤ)] := fun h =>
      absurd ((hmark _ ho').1.mpr h) (by rw [← h40]; exact not_lt.mpr hneg)
    have hk2 := hk1
    obtain ⟨-, k11, -, k13, -, k45, -, -, -, -, -, -, -, k44⟩ := hk2
    refine ⟨hk1.agr (E := [16, 17, 18, 19, 42, 20]) (fun x hx => ?_) (by decide), ?_,
      fun t i ht => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp only [finOps, runOps, Op.sem, vupd_reg_ne _ _ _ _ hx.2.2.2.2.2,
        vupd_reg_ne _ _ _ _ hx.2.2.2.2.1, vupd_reg_ne _ _ _ _ hx.2.2.2.1,
        vupd_reg_ne _ _ _ _ hx.2.2.1, vupd_reg_ne _ _ _ _ hx.2.1, vupd_reg_ne _ _ _ _ hx.1]
    · simp only [decRegs, if_neg hc]
      simp only [finOps, runOps, Op.sem, vupd_reg_ne, vupd_same, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, k13, k44]
      norm_num
    · rw [runOps_frame low finOps (by decide) _ ht, runOps_frame low decA (by decide) _ ht]


/-! ## Phase 4: toss all coins into frame 4 -/

def randA : List Op := [.set 26 0, .add 27 19 44]
def P_rand : Block := (opsB randA).seq (randLoop 14 26 27 25 11)

theorem VTc_rand_phase (L NB V Wb : ℕ) (hK : 100 ≤ K) (hNB : NB ≤ V) (hV10 : 10 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hW : 10 ≤ Wb) (R : St → Prop) (hR : ∀ σ σ', R σ → RAgr σ σ' [26, 27, 25] →
      (∀ t i, t ≠ 1 → t ≠ 4 → σ' t i = σ t i) → R σ') :
    VTc K low ω P_rand
      (fun s => Kregs L s.1 ∧ R s.1 ∧ s.1 1 19 = NB ∧ (∀ i, s.1 4 i = 0))
      (fun s s' => Kregs L s'.1 ∧ R s'.1 ∧
        (∀ i, s'.1 4 i = if i < NB then bitv (ω (s.2 + i)) else 0) ∧
        (∀ t i, t ≠ 1 → t ≠ 4 → s'.1 t i = s.1 t i) ∧ s'.2 = s.2 + NB)
      (fun _ => 2 * U K Wb + (7 * NB + 2) * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  have ha := VTc_of_VT ((VT_ops (K := K) (low := low) (ω := ω) Wb randA (by decide)).strengthen
    (fun σ => Kregs L σ ∧ R σ ∧ σ 1 19 = NB ∧ (∀ i, σ 4 i = 0)) (fun σ ⟨hk, _, h19, _⟩ => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, k44⟩ := hk
      simp only [randA, okOps, Op.ok, Op.sem, vupd_reg_ne _ _ _ _ (show (19 : ℕ) ≠ 26 by decide),
        vupd_reg_ne _ _ _ _ (show (44 : ℕ) ≠ 26 by decide), h19, k44]
      exact ⟨wl_le (by simp) hVW, ⟨wl_le (by simp; omega) hVW, wl_le (by simp) hVW⟩, trivial⟩))
  have hr := VTc_randLoop (K := K) (low := low) (ω := ω) (rT := 14) (rI := 26) (rR := 27)
    (rB := 25) (r1 := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 4 NB Wb (by norm_num) (by omega) (by omega)
    (wl_le (by simp; omega) hVW) (wl_le (by simp; omega) hVW)
  have hs := VTc_seq ha hr (fun s s' hP ⟨⟨_, e⟩, _⟩ => by
    obtain ⟨hk, _, h19, _⟩ := hP
    rw [e]
    obtain ⟨-, k11, -, -, k14, -, -, -, -, -, -, -, -, k44⟩ := hk
    simp only [randA, runOps, Op.sem, vupd_reg_ne _ _ _ _ (show (14 : ℕ) ≠ 27 by decide),
      vupd_reg_ne _ _ _ _ (show (14 : ℕ) ≠ 26 by decide),
      vupd_reg_ne _ _ _ _ (show (26 : ℕ) ≠ 27 by decide),
      vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 27 by decide),
      vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 26 by decide),
      vupd_reg_ne _ _ _ _ (show (19 : ℕ) ≠ 26 by decide),
      vupd_reg_ne _ _ _ _ (show (44 : ℕ) ≠ 26 by decide), vupd_same, k14, k11, h19, k44]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial | (push_cast; ring) | norm_num)
    (fun _ => 2 * U K Wb + (7 * NB + 2) * U K Wb)
    (fun _ _ _ _ => by simp only [randA, List.length_cons, List.length_nil]; push_cast; linarith)
  refine hs.conseq (fun s h => h) ?_ (fun _ _ => le_rfl)
  rintro s s'' hP ⟨s', ⟨⟨-, e⟩, e2⟩, hbits, hfr, hag, hco⟩
  obtain ⟨hk, hRs, h19, h4⟩ := hP
  have hfr1 : ∀ t i, t ≠ 1 → s'.1 t i = s.1 t i := fun t i ht => by
    rw [e]; exact runOps_frame low randA (by decide) s.1 ht i
  have hag1 : RAgr s.1 s'.1 [26, 27, 25] := fun x hx => by
    rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp only [randA, runOps, Op.sem, vupd_reg_ne _ _ _ _ hx.1, vupd_reg_ne _ _ _ _ hx.2.1]
  have hagT := hag1.trans hag
  have hfrT : ∀ t i, t ≠ 1 → t ≠ 4 → s''.1 t i = s.1 t i := fun t i ht ht4 => by
    rw [hfr t i ht (by omega), hfr1 t i ht]
  refine ⟨hk.agr hagT (by decide), hR _ _ hRs hagT hfrT, fun i => ?_, hfrT, ?_⟩
  · split_ifs with hi
    · rw [hbits i hi, e2]
    · rw [hfr 4 i (by decide) (by omega), hfr1 4 i (by decide), h4]
  · rw [hco, e2]

end Phases

end TOP
end SubsetSumPartialMatch.SubsetSum


