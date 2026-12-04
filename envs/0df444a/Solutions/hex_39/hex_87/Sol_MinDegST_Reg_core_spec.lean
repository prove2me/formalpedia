-- Prove2me | solution 1 for MinDegST.Reg.core_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:29:00.856735+00:00
-- url     : https://prove2.me/submissions/6264c4b2-18a0-45ac-8933-88060623a80a

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Theorems.hex_ca.hex_cd.Thm_MinDegST_Reg_merge_spec
import Theorems.hex_14.hex_6d.Thm_MinDegST_Reg_bfs_spec

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_mono {s : Stmt} {Q' : ℕ → Regs → Prop} (h : Runs V s σ Q)
    (hQ : ∀ k σ', Q k σ' → Q' k σ') : Runs V s σ Q' := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, hQ _ _ h2⟩

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

theorem r_skip (h : Q 0 σ) : Runs V .skip σ Q := ⟨0, _, .skip σ, h⟩

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_sub {d a b : ℕ} (hv : (σ a - σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a - σ b))) :
    Runs V (.sub d a b) σ Q := ⟨1, _, .sub d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

theorem r_ifle {x y : ℕ} {a b : Stmt}
    (ht : σ x ≤ σ y → Runs V a σ (fun k σ' => Q (k + 1) σ'))
    (hf : ¬ σ x ≤ σ y → Runs V b σ (fun k σ' => Q (k + 2) σ')) : Runs V (.ifle x y a b) σ Q := by
  by_cases h : σ x ≤ σ y
  · obtain ⟨k, σ', h1, h2⟩ := ht h
    exact ⟨k + 1, σ', .ifle_t _ _ _ _ _ _ _ h h1, h2⟩
  · obtain ⟨k, σ', h1, h2⟩ := hf h
    exact ⟨k + 2, σ', .ifle_f _ _ _ _ _ _ _ h h1, h2⟩

end rules

/-- **While rule with an indexed invariant**: `I p σ` says that the invariant holds with
remaining potential `p` (for potentials that are not a function of the registers). -/
theorem r_whileP {V x y : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : ℕ → Regs → Prop) (p0 : ℕ) (h0 : I p0 σ)
    (hstep : ∀ p σ, I p σ → σ x < σ y →
      Runs V body σ (fun k σ' => ∃ p', I p' σ' ∧ k + 2 + p' ≤ p))
    (hQ : ∀ k p σ', I p σ' → ¬ σ' x < σ' y → k + p ≤ p0 + 1 → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  have key : ∀ p σ, I p σ → ∃ k σ' p', Exec V (.whilelt x y body) σ k σ' ∧
      I p' σ' ∧ ¬ σ' x < σ' y ∧ k + p' ≤ p + 1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro σ hI
      by_cases hc : σ x < σ y
      · obtain ⟨k1, σ1, h1, p1, hI1, hk1⟩ := hstep p σ hI hc
        obtain ⟨k2, σ2, p2, h2, hI2, hc2, hk2⟩ := ih p1 (by omega) σ1 hI1
        exact ⟨k1 + k2 + 2, σ2, p2, .while_step _ _ _ _ _ _ _ _ hc h1 h2, hI2, hc2, by omega⟩
      · exact ⟨1, σ, p, .while_done _ _ _ _ hc, hI, hc, by omega⟩
  obtain ⟨k, σ', p', h1, h2, h3, h4⟩ := key p0 σ h0
  exact ⟨k, σ', h1, hQ k p' σ' h2 h3 h4⟩

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_addN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hV : x + y ≤ V)
    (h : Q 1 (update σ d ((x + y : ℕ) : ℤ))) : Runs V (.add d a b) σ Q := by
  have e : σ a + σ b = ((x + y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_add]
  exact r_add (by rw [e, Int.natAbs_natCast]; exact hV) (by rw [e]; exact h)

theorem r_subN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hyx : y ≤ x) (hV : x ≤ V)
    (h : Q 1 (update σ d ((x - y : ℕ) : ℤ))) : Runs V (.sub d a b) σ Q := by
  have e : σ a - σ b = ((x - y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_sub hyx]
  refine r_sub ?_ (by rw [e]; exact h)
  rw [e, Int.natAbs_natCast]
  exact le_trans (Nat.sub_le _ _) hV

/-- Load from the (natural) address held in register `a`. -/
theorem r_loadN {d a : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ x = v)
    (h : Q 1 (update σ d v)) : Runs V (.load d a) σ Q := by
  refine r_load ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

/-- Store register `s` at the (natural) address held in register `a`. -/
theorem r_storeN {a s : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ s = v)
    (h : Q 1 (update σ x v)) : Runs V (.store a s) σ Q := by
  refine r_store ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

end natRules

end MinDegST.RAM
end

section
/-! The abstract model of the region procedure on a rooted tree: connected node sets, the merge
step, and the union-find state with union by size. -/

set_option autoImplicit false

namespace MinDegST.Reg

open Function

/-! ## Rooted trees -/

/-! ## The merge step -/

/-! ## The family of classes -/

theorem mem_cls {cov : Finset ℕ} {rep : ℕ → ℕ} {u v : ℕ} :
    u ∈ cls cov rep v ↔ u ∈ cov ∧ rep u = rep v := by simp [cls]

theorem mem_fam {cov : Finset ℕ} {rep : ℕ → ℕ} {R : Finset ℕ} :
    R ∈ fam cov rep ↔ ∃ v ∈ cov, cls cov rep v = R := by simp [fam]

theorem cls_congr {cov : Finset ℕ} {rep : ℕ → ℕ} {u v : ℕ} (h : rep u = rep v) :
    cls cov rep u = cls cov rep v := by simp [cls, h]

theorem self_mem_cls {cov : Finset ℕ} {rep : ℕ → ℕ} {v : ℕ} (h : v ∈ cov) : v ∈ cls cov rep v :=
  mem_cls.2 ⟨h, rfl⟩

theorem fam_cls {cov : Finset ℕ} {rep : ℕ → ℕ} {R : Finset ℕ} (hR : R ∈ fam cov rep) {v : ℕ}
    (h : v ∈ R) : v ∈ cov ∧ cls cov rep v = R := by
  obtain ⟨a, _, rfl⟩ := mem_fam.1 hR
  exact ⟨(mem_cls.1 h).1, cls_congr (mem_cls.1 h).2⟩

/-! ## The union-find state -/

section uf
variable {T cov : Finset ℕ} {pr up rep sz top : ℕ → ℕ}

theorem UF.rep_rep (h : UF T pr cov up rep sz top) {v : ℕ} (hv : v ∈ cov) :
    rep (rep v) = rep v := h.root _ (h.rep_cov v hv) (h.up_rep v hv)

theorem UF.cls_rep (h : UF T pr cov up rep sz top) {v : ℕ} (hv : v ∈ cov) :
    cls cov rep (rep v) = cls cov rep v := cls_congr (h.rep_rep hv)

/-- Cover the node `p` as a singleton class. -/
theorem UF.cover (h : UF T pr cov up rep sz top) {p : ℕ} (hp : p ∈ T) (hn : p ∉ cov) :
    UF T pr (insert p cov) (update up p p) (update rep p p) (update sz p 1) (update top p p) ∧
      cls (insert p cov) (update rep p p) p = {p} ∧
      (∀ v ∈ cov, cls (insert p cov) (update rep p p) v = cls cov rep v) ∧
      pot T (insert p cov) (update up p p) + 1 = pot T cov up := by
  have ne : ∀ v ∈ cov, v ≠ p := fun v hv e => hn (e ▸ hv)
  have hrep : ∀ v ∈ cov, rep v ≠ p := fun v hv => ne _ (h.rep_cov v hv)
  have c1 : cls (insert p cov) (update rep p p) p = {p} := by
    ext u
    rw [mem_cls, Finset.mem_insert, Finset.mem_singleton, update_self]
    constructor
    · rintro ⟨hu | hu, e⟩
      · exact hu
      · rw [update_of_ne (ne u hu)] at e
        exact absurd e (hrep u hu)
    · rintro rfl; exact ⟨Or.inl rfl, update_self ..⟩
  have c2 : ∀ v ∈ cov, cls (insert p cov) (update rep p p) v = cls cov rep v := by
    intro v hv
    ext u
    rw [mem_cls, mem_cls, Finset.mem_insert, update_of_ne (ne v hv)]
    constructor
    · rintro ⟨rfl | hu, e⟩
      · rw [update_self] at e
        exact absurd e.symm (hrep v hv)
      · rw [update_of_ne (ne u hu)] at e
        exact ⟨hu, e⟩
    · rintro ⟨hu, e⟩
      exact ⟨Or.inr hu, by rw [update_of_ne (ne u hu)]; exact e⟩
  have hup : ∀ v ∈ cov, update up p p v = up v := fun v hv => update_of_ne (ne v hv) ..
  refine ⟨?_, c1, c2, ?_⟩
  · constructor
    · exact Finset.insert_subset hp h.sub
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]; exact Finset.mem_insert_self _ _
      · rw [update_of_ne (ne v hv)]; exact Finset.mem_insert_of_mem (h.rep_cov v hv)
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]; exact Finset.mem_insert_self _ _
      · rw [hup v hv]; exact Finset.mem_insert_of_mem (h.up_cov v hv)
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]
      · rw [hup v hv, update_of_ne (ne _ (h.up_cov v hv)), update_of_ne (ne v hv)]
        exact h.rep_up v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro _; exact update_self ..
      · rw [hup v hv, update_of_ne (ne v hv)]; exact h.root v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self, update_self]
      · rw [update_of_ne (ne v hv), hup _ (h.rep_cov v hv)]; exact h.up_rep v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro e; exact absurd (update_self ..) e
      · rw [hup v hv]
        intro e
        rw [update_of_ne (ne v hv), update_of_ne (ne _ (h.up_cov v hv))]
        exact h.size_up v hv e
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]
      · rw [update_of_ne (ne v hv)]; exact h.sz_pos v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]; exact Finset.card_pos.2 ⟨v, hp⟩
      · rw [update_of_ne (ne v hv)]; exact h.sz_le v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro _; rw [update_self, c1, Finset.card_singleton]
      · rw [hup v hv]
        intro e
        rw [update_of_ne (ne v hv), c2 v hv]; exact h.sz_root v hv e
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro _; rw [update_self, c1]; exact Finset.mem_singleton_self _
      · rw [hup v hv]
        intro e
        rw [update_of_ne (ne v hv), c2 v hv]; exact h.top_mem v hv e
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro _ u hu hne
        rw [c1, Finset.mem_singleton] at hu
        rw [update_self] at hne
        exact absurd hu hne
      · rw [hup v hv]
        intro e
        rw [update_of_ne (ne v hv), c2 v hv]; exact h.top_par v hv e
  · unfold pot
    have e : (insert p cov).filter (fun v => update up p p v = v)
        = insert p (cov.filter fun v => up v = v) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hv, e⟩
        · exact Or.inl rfl
        · rw [hup v hv] at e; exact Or.inr ⟨hv, e⟩
      · rintro (rfl | ⟨hv, e⟩)
        · exact ⟨Or.inl rfl, update_self ..⟩
        · exact ⟨Or.inr hv, by rw [hup v hv]; exact e⟩
    rw [e, Finset.card_insert_of_notMem (fun h' => hn (Finset.mem_filter.1 h').1),
      Finset.card_insert_of_notMem hn]
    have : (insert p cov).card ≤ T.card := Finset.card_le_card (Finset.insert_subset hp h.sub)
    rw [Finset.card_insert_of_notMem hn] at this
    omega

end uf

/-! ## Ancestors, and the parent of the deeper top -/

section anc
variable {T S : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}

end anc

/-! ## One merge step from the invariant of the merge loop -/

end MinDegST.Reg
end

section
/-! The union-find part of the program: `find`, `cover`, `union`, `merge`. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Memory layout -/

theorem Const.frame {n H0 k : ℕ} {σ σ' : Regs} (h : Const n H0 k σ)
    (e : ∀ a, a < 20 ∨ a = 24 → σ' a = σ a) : Const n H0 k σ' where
  r2 := by rw [e 2 (by omega)]; exact h.r2
  r3 := by rw [e 3 (by omega)]; exact h.r3
  r4 := by rw [e 4 (by omega)]; exact h.r4
  r5 := by rw [e 5 (by omega)]; exact h.r5
  r6 := by rw [e 6 (by omega)]; exact h.r6
  r7 := by rw [e 7 (by omega)]; exact h.r7
  r8 := by rw [e 8 (by omega)]; exact h.r8
  r9 := by rw [e 9 (by omega)]; exact h.r9
  r10 := by rw [e 10 (by omega)]; exact h.r10
  r11 := by rw [e 11 (by omega)]; exact h.r11
  r12 := by rw [e 12 (by omega)]; exact h.r12
  r13 := by rw [e 13 (by omega)]; exact h.r13
  r14 := by rw [e 14 (by omega)]; exact h.r14
  r15 := by rw [e 15 (by omega)]; exact h.r15
  r16 := by rw [e 16 (by omega)]; exact h.r16
  r17 := by rw [e 17 (by omega)]; exact h.r17
  r18 := by rw [e 18 (by omega)]; exact h.r18
  r19 := by rw [e 19 (by omega)]; exact h.r19
  r24 := by rw [e 24 (by omega)]; exact h.r24

theorem Inst.card_le {n H0 V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
    (g : Inst n H0 V T r pr dep) : T.card ≤ n := by
  have : T ⊆ Finset.range n := fun v hv => Finset.mem_range.2 (g.sub v hv)
  simpa using Finset.card_le_card this

theorem UMem.frame {n H0 : ℕ} {T : Finset ℕ} {pr dep : ℕ → ℕ} {σ σ' : Regs} {cov : Finset ℕ}
    {up sz top : ℕ → ℕ} {qc : List ℕ} (h : UMem n H0 T pr dep σ cov up sz top qc)
    (hT : ∀ v ∈ T, v < n) (hc : cov ⊆ T) (hl : qc.length ≤ n) (hH : 128 ≤ H0)
    (e41 : σ' 41 = σ 41)
    (e : ∀ a, H0 + 4 * n ≤ a → a < H0 + 11 * n → (a < H0 + 9 * n ∨ H0 + 10 * n ≤ a) →
      σ' a = σ a) : UMem n H0 T pr dep σ' cov up sz top qc where
  up_mem v hv := by
    have := hT v hv
    rw [e _ (by omega) (by omega) (by omega)]; exact h.up_mem v hv
  sz_mem v hv := by
    have := hT v (hc hv)
    rw [e _ (by omega) (by omega) (by omega)]; exact h.sz_mem v hv
  top_mem v hv hr := by
    have := hT v (hc hv)
    rw [e _ (by omega) (by omega) (by omega)]; exact h.top_mem v hv hr
  par_mem v hv := by
    have := hT v hv
    rw [e _ (by omega) (by omega) (by omega)]; exact h.par_mem v hv
  dep_mem v hv := by
    have := hT v hv
    rw [e _ (by omega) (by omega) (by omega)]; exact h.dep_mem v hv
  q_mem i hi := by
    rw [e _ (by omega) (by omega) (by omega)]; exact h.q_mem i hi
  tail := by rw [e41]; exact h.tail
  q_nodup := h.q_nodup
  q_set := h.q_set

theorem UMem.len_le {n H0 : ℕ} {T : Finset ℕ} {pr dep : ℕ → ℕ} {σ : Regs} {cov : Finset ℕ}
    {up sz top : ℕ → ℕ} {qc : List ℕ} (h : UMem n H0 T pr dep σ cov up sz top qc)
    (hc : cov ⊆ T) : qc.length ≤ T.card := by
  rw [← List.toFinset_card_of_nodup h.q_nodup]
  refine Finset.card_le_card (fun v hv => hc ?_)
  exact (h.q_set v).1 (List.mem_toFinset.1 hv)

theorem UFrame.reg {n H0 : ℕ} {T : Finset ℕ} {σ σ' : Regs} (h : UFrame n H0 T σ σ')
    (hH : 128 ≤ H0) {a : ℕ} (ha : a < 41 ∨ (71 ≤ a ∧ a < 128)) : σ' a = σ a :=
  h a (by omega) (fun v _ => by omega) (by omega)

/-! ## `find` -/

theorem size_double {a b : ℕ} (ha : 1 ≤ a) (h : 2 * a ≤ b) : Nat.size a + 1 ≤ Nat.size b := by
  have e : Nat.size (a <<< 1) = Nat.size a + 1 := Nat.size_shiftLeft (by omega) 1
  rw [← e, Nat.shiftLeft_eq]
  exact Nat.size_le_size (by omega)

section findsec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ} {σ : Regs}

theorem find_spec (g : Inst n H0 V T r pr dep) (c : Const n H0 k σ)
    (u : UF T pr cov up rep sz top) (m : UMem n H0 T pr dep σ cov up sz top qc)
    {x : ℕ} (hx : x ∈ cov) (h42 : σ 42 = (x : ℤ)) :
    Runs V find σ (fun t σ' => t ≤ fc n ∧ σ' 42 = (rep x : ℤ) ∧
      (∀ a, a < 42 ∨ 48 ≤ a → σ' a = σ a)) := by
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  unfold find
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_whileP (fun p τ => (∀ a, a < 42 ∨ 48 ≤ a → τ a = σ a) ∧ ∃ y ∈ cov, rep y = rep x ∧
      τ 42 = (y : ℤ) ∧
      ((τ 43 = 1 ∧ 10 * (Nat.size n + 1 - Nat.size (sz y)) + 10 ≤ p) ∨
        (τ 43 = 0 ∧ y = rep x)))
    (10 * (Nat.size n + 1) + 10) ?_ ?_ ?_
  · refine ⟨fun a ha => ?_, x, hx, rfl, ?_, Or.inl ⟨?_, ?_⟩⟩
    · simp (disch := omega) only [update_of_ne]
    · simp (disch := omega) only [update_of_ne, h42]
    · exact update_self ..
    · omega
  · rintro p τ ⟨hk, y, hy, hr, h42', hcase⟩ hlt
    have h19 : τ 19 = 0 := by rw [hk 19 (by omega)]; exact c.r19
    have h3 : τ 3 = ((1 : ℕ) : ℤ) := by rw [hk 3 (by omega)]; exact c.r3
    have h11 : τ 11 = ((H0 + 6 * n : ℕ) : ℤ) := by rw [hk 11 (by omega)]; exact c.r11
    obtain ⟨h43, hp⟩ : τ 43 = 1 ∧ 10 * (Nat.size n + 1 - Nat.size (sz y)) + 10 ≤ p := by
      rcases hcase with h | ⟨h, _⟩
      · exact h
      · rw [h19, h] at hlt; exact absurd hlt (lt_irrefl _)
    have hyn : y < n := g.sub y (u.sub hy)
    have hzc := u.up_cov y hy
    have hzn : up y < n := g.sub _ (u.sub hzc)
    have hmem : τ (H0 + 6 * n + y) = ((up y + 1 : ℕ) : ℤ) := by
      rw [hk _ (by omega), m.up_mem y (u.sub hy), if_pos hy]
    unfold findBody
    refine r_seq (r_addN (H0 + 6 * n) y (by exact h11) h42' (by omega) ?_)
    refine r_seq (r_loadN (H0 + 6 * n + y) ((up y + 1 : ℕ) : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, hmem]) ?_)
    refine r_seq (r_addN y 1 (by simp (disch := omega) only [update_of_ne, h42'])
      (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
    have hstep : up y ≠ y → ∀ (τ' : Regs), τ' 45 = ((up y + 1 : ℕ) : ℤ) → τ' 3 = ((1 : ℕ) : ℤ) →
        τ' 43 = 1 → (∀ a, a < 42 ∨ 48 ≤ a → τ' a = σ a) →
        Runs V (.sub 42 45 3) τ' (fun t σ' => t = 1 ∧
          (∀ a, a < 42 ∨ 48 ≤ a → σ' a = σ a) ∧ ∃ y ∈ cov, rep y = rep x ∧
          σ' 42 = (y : ℤ) ∧ σ' 43 = 1 ∧ 10 * (Nat.size n + 1 - Nat.size (sz y)) + 20 ≤ p) := by
      intro hne τ' e45 e3 e43 ek
      refine r_subN (up y + 1) 1 e45 e3 (by omega) (by omega) ?_
      refine ⟨rfl, fun a ha => ?_, up y, hzc, (u.rep_up y hy).trans hr, ?_, ?_, ?_⟩
      · simp (disch := omega) only [update_of_ne]; exact ek a ha
      · rw [update_self]; simp
      · simp (disch := omega) only [update_of_ne, e43]
      · have h1 := size_double (u.sz_pos y hy) (u.size_up y hy hne)
        have h2 : Nat.size (sz (up y)) ≤ Nat.size n :=
          Nat.size_le_size (le_trans (u.sz_le _ hzc) hTn)
        omega
    refine r_ifle (fun h1 => ?_) (fun h1 => ?_)
    · refine r_ifle (fun h2 => ?_) (fun h2 => ?_)
      · have e : up y = y := by
          simp (disch := omega) only [update_self, update_of_ne] at h1 h2
          omega
        have : y = rep x := by
          have := u.root y hy e
          omega
        refine r_const (by simp) ?_
        refine ⟨0, ⟨fun a ha => ?_, y, hy, hr, ?_, Or.inr ⟨update_self .., this⟩⟩, by omega⟩
        · simp (disch := omega) only [update_of_ne]; exact hk a ha
        · simp (disch := omega) only [update_of_ne, h42']
      · have hne : up y ≠ y := by
          intro e
          simp (disch := omega) only [update_self, update_of_ne] at h2
          rw [e] at h2; exact h2 le_rfl
        refine r_mono (hstep hne _ (by simp (disch := omega) only [update_of_ne, update_self])
          (by simp (disch := omega) only [update_of_ne, h3])
          (by simp (disch := omega) only [update_of_ne, h43])
          (fun a ha => by simp (disch := omega) only [update_of_ne]; exact hk a ha)) ?_
        rintro t σ' ⟨ht, e1, y', hy', hr', e2, e3, e4⟩
        exact ⟨10 * (Nat.size n + 1 - Nat.size (sz y')) + 10,
          ⟨e1, y', hy', hr', e2, Or.inl ⟨e3, le_rfl⟩⟩, by omega⟩
    · have hne : up y ≠ y := by
        intro e
        simp (disch := omega) only [update_self, update_of_ne] at h1
        rw [e] at h1; exact h1 le_rfl
      refine r_mono (hstep hne _ (by simp (disch := omega) only [update_of_ne, update_self])
        (by simp (disch := omega) only [update_of_ne, h3])
        (by simp (disch := omega) only [update_of_ne, h43])
        (fun a ha => by simp (disch := omega) only [update_of_ne]; exact hk a ha)) ?_
      rintro t σ' ⟨ht, e1, y', hy', hr', e2, e3, e4⟩
      exact ⟨10 * (Nat.size n + 1 - Nat.size (sz y')) + 10,
        ⟨e1, y', hy', hr', e2, Or.inl ⟨e3, le_rfl⟩⟩, by omega⟩
  · rintro t p τ ⟨hk, y, hy, hr, h42', hcase⟩ hnlt ht
    have h19 : τ 19 = 0 := by rw [hk 19 (by omega)]; exact c.r19
    rcases hcase with ⟨h, _⟩ | ⟨_, h⟩
    · rw [h19, h] at hnlt; exact absurd Int.zero_lt_one hnlt
    · refine ⟨?_, by rw [h42', h], hk⟩
      unfold fc; omega

end findsec

/-! ## `cover` and `union` -/

section uops
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ} {σ : Regs}

theorem cover_spec (g : Inst n H0 V T r pr dep) (c : Const n H0 k σ)
    (u : UF T pr cov up rep sz top) (m : UMem n H0 T pr dep σ cov up sz top qc)
    {p : ℕ} (hp : p ∈ T) (hn : p ∉ cov) (h61 : σ 61 = (p : ℤ)) :
    Runs V cover σ (fun t σ' => t = 10 ∧
      UMem n H0 T pr dep σ' (insert p cov) (update up p p) (update sz p 1) (update top p p)
        (qc ++ [p]) ∧
      UFrame n H0 T σ σ' ∧ (∀ a, a < 41 ∨ (42 ≤ a ∧ a < 62) ∨ (65 ≤ a ∧ a < 128) →
        σ' a = σ a)) := by
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hpn := g.sub p hp
  have hlen : qc.length < n := by
    have h1 : (qc ++ [p]).Nodup := by
      refine m.q_nodup.append (List.nodup_singleton _) ?_
      intro v hv hv'
      rw [List.mem_singleton] at hv'
      exact hn ((m.q_set p).1 (hv' ▸ hv))
    have h2 : (qc ++ [p]).toFinset ⊆ T := by
      intro v hv
      rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact u.sub ((m.q_set v).1 hv)
      · exact hp
    have := Finset.card_le_card h2
    rw [List.toFinset_card_of_nodup h1, List.length_append, List.length_singleton] at this
    omega
  have h11 := c.r11
  have h12 := c.r12
  have h13 := c.r13
  have h15 := c.r15
  have h3 := c.r3
  have h41 := m.tail
  unfold cover
  refine r_seq (r_addN (H0 + 6 * n) p h11 h61 (by omega) ?_)
  refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, h61])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 6 * n + p) ((p + 1 : ℕ) : ℤ)
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]) ?_)
  refine r_seq (r_addN (H0 + 7 * n) p (by simp (disch := omega) only [update_of_ne, h12])
    (by simp (disch := omega) only [update_of_ne, h61]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 7 * n + p) ((1 : ℕ) : ℤ)
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) ?_)
  refine r_seq (r_addN (H0 + 8 * n) p (by simp (disch := omega) only [update_of_ne, h13])
    (by simp (disch := omega) only [update_of_ne, h61]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 8 * n + p) (p : ℤ)
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h61]) ?_)
  refine r_seq (r_addN (H0 + 10 * n) qc.length (by simp (disch := omega) only [update_of_ne, h15])
    (by simp (disch := omega) only [update_of_ne, h41]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 10 * n + qc.length) (p : ℤ)
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h61]) ?_)
  refine r_addN qc.length 1 (by simp (disch := omega) only [update_of_ne, h41])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_
  have hcov : ∀ v ∈ cov, v ≠ p := fun v hv e => hn (e ▸ hv)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · constructor
    · intro v hv
      have := g.sub v hv
      by_cases e : v = p
      · subst e
        rw [if_pos (Finset.mem_insert_self _ _), update_self]
        simp (disch := omega) only [update_of_ne, update_self]
      · simp (disch := omega) only [update_of_ne, Finset.mem_insert]
        rw [m.up_mem v hv]
        simp [e]
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · simp (disch := omega) only [update_of_ne, update_self]
      · have := g.sub v (u.sub hv)
        have := hcov v hv
        simp (disch := omega) only [update_of_ne]
        exact m.sz_mem v hv
    · intro v hv hr
      rcases Finset.mem_insert.1 hv with rfl | hv
      · simp (disch := omega) only [update_of_ne, update_self]
      · have := g.sub v (u.sub hv)
        have := hcov v hv
        rw [update_of_ne this] at hr
        simp (disch := omega) only [update_of_ne]
        exact m.top_mem v hv hr
    · intro v hv
      have := g.sub v hv
      simp (disch := omega) only [update_of_ne]
      exact m.par_mem v hv
    · intro v hv
      have := g.sub v hv
      simp (disch := omega) only [update_of_ne]
      exact m.dep_mem v hv
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases e : i = qc.length
      · subst e
        rw [List.getElem_append_right (le_refl _)]
        simp (disch := omega) only [update_of_ne, update_self]
        simp
      · have hi' : i < qc.length := by omega
        rw [List.getElem_append_left hi']
        simp (disch := omega) only [update_of_ne]
        exact m.q_mem i hi'
    · rw [update_self, List.length_append, List.length_singleton]
    · refine m.q_nodup.append (List.nodup_singleton _) ?_
      intro v hv hv'
      rw [List.mem_singleton] at hv'
      exact hn ((m.q_set p).1 (hv' ▸ hv))
    · intro v
      rw [List.mem_append, List.mem_singleton, Finset.mem_insert, m.q_set]
      exact or_comm
  · intro a h1 h2 h3
    have := h2 p hp
    simp (disch := omega) only [update_of_ne]
  · intro a ha
    simp (disch := omega) only [update_of_ne]

end uops

/-! ## `merge` -/

section msec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ}

end msec

end MinDegST.Reg
end

section
/-! The region procedure on one molecule: breadth-first search, initial regions, the queue of
covered nodes, and the output of the regions. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Linked lists -/

theorem LList.mono {σ σ' : Regs} {lo hi hi' : ℕ} (hh : hi ≤ hi')
    (e : ∀ a, lo ≤ a → a < hi → σ' a = σ a) {p : ℤ} {l : List ℕ} (h : LList σ lo hi p l) :
    LList σ' lo hi' p l := by
  induction l generalizing p with
  | nil => exact h
  | cons w t ih =>
    obtain ⟨a, h1, h2, h3, h4, h5⟩ := h
    refine ⟨a, h1, h2, by omega, by rw [e a h2 (by omega)]; exact h4, ?_⟩
    rw [e (a + 1) (by omega) (by omega)]
    exact ih h5

theorem Stat.frame {n H0 k j lo hi : ℕ} {T : Finset ℕ} {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ}
    {σ σ' : Regs} (h : Stat n H0 k j lo hi T adj fl dF σ) (hT : ∀ v ∈ T, v < n)
    (hH : 128 ≤ H0) (hlo : H0 + 15 * n + 8 ≤ lo)
    (er : ∀ a, a < 21 ∨ a = 24 → σ' a = σ a)
    (em : ∀ a, (H0 ≤ a ∧ a < H0 + 3 * n) ∨ lo ≤ a → σ' a = σ a) :
    Stat n H0 k j lo hi T adj fl dF σ' where
  cn := h.cn.frame (fun a ha => er a (by omega))
  r20 := by rw [er 20 (by omega)]; exact h.r20
  g v hv := by
    have := hT v hv
    rw [em _ (by omega)]
    exact (h.g v hv).mono le_rfl (fun a ha _ => em a (Or.inr ha))
  f v hv := by
    have := hT v hv
    rw [em _ (by omega)]
    exact (h.f v hv).mono le_rfl (fun a ha _ => em a (Or.inr ha))
  d v hv := by
    have := hT v hv
    rw [em _ (by omega)]; exact h.d v hv

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## Breadth-first search -/

theorem nodup_len_le {l : List ℕ} {T : Finset ℕ} (h : l.Nodup) (s : ∀ v ∈ l, v ∈ T) :
    l.length ≤ T.card := by
  rw [← List.toFinset_card_of_nodup h]
  exact Finset.card_le_card (fun v hv => s v (List.mem_toFinset.1 hv))

theorem QMem.frame {n H0 j : ℕ} {pr dep : ℕ → ℕ} {T : Finset ℕ} {ql : List ℕ} {σ σ' : Regs}
    (h : QMem n H0 j pr dep T ql σ) (hT : ∀ v ∈ T, v < n) (hc : T.card ≤ n) (hH : 128 ≤ H0)
    (e31 : σ' 31 = σ 31)
    (e : ∀ a, (H0 + 3 * n ≤ a ∧ a < H0 + 6 * n) ∨ (H0 + 9 * n ≤ a ∧ a < H0 + 10 * n) →
      σ' a = σ a) : QMem n H0 j pr dep T ql σ' where
  nodup := h.nodup
  sub := h.sub
  q i hi := by
    have := nodup_len_le h.nodup h.sub
    rw [e _ (by omega)]; exact h.q i hi
  cnt := by rw [e31]; exact h.cnt
  par v hv := by
    have := hT v (h.sub v hv)
    rw [e _ (by omega)]; exact h.par v hv
  dp v hv := by
    have := hT v (h.sub v hv)
    rw [e _ (by omega)]; exact h.dp v hv
  st v hv := by
    have := hT v (h.sub v hv)
    rw [e _ (by omega)]; exact h.st v hv

end
end MinDegST.Reg
end

section
/-! The rest of the region procedure on one molecule: initial regions, the queue of covered
nodes, the member lists and the output; and the statement about the whole procedure. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-- The singletons of the slack nodes. -/
theorem fam_id (cov : Finset ℕ) (rep : ℕ → ℕ) (h : ∀ v ∈ cov, rep v = v) :
    fam cov rep = cov.image fun v => {v} := by
  refine Finset.image_congr (fun v hv => ?_)
  ext u
  rw [mem_cls, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, e⟩
    rwa [h u hu, h v hv] at e
  · rintro rfl
    exact ⟨hv, rfl⟩

theorem pot_le (T cov : Finset ℕ) (up : ℕ → ℕ) (h : cov ⊆ T) : pot T cov up ≤ 2 * T.card := by
  unfold pot
  have h1 := Finset.card_le_card h
  have h2 := Finset.card_filter_le cov (fun v => up v = v)
  omega

theorem UF.empty (T : Finset ℕ) (pr up rep sz top : ℕ → ℕ) : UF T pr ∅ up rep sz top := by
  constructor <;> simp

/-! ## The frame of the whole procedure -/

theorem CFrame.trans {n H0 : ℕ} {T : Finset ℕ} {wp : ℕ} {σ σ₁ σ₂ : Regs}
    (h1 : CFrame n H0 T wp σ σ₁) (h2 : CFrame n H0 T wp σ₁ σ₂) : CFrame n H0 T wp σ σ₂ :=
  fun a w x y z => (h2 a w x y z).trans (h1 a w x y z)

theorem BFrame.core {n H0 : ℕ} {T : Finset ℕ} {wp : ℕ} {σ σ' : Regs}
    (h : BFrame n H0 T σ σ') (hH : 128 ≤ H0) : CFrame n H0 T wp σ σ' := by
  intro a h1 h2 h3 _
  refine h a (by omega) (fun v hv => ?_) (by omega)
  exact ⟨(h2 v hv).1, (h2 v hv).2.1, (h2 v hv).2.2.1⟩

theorem CFrame.reg {n H0 : ℕ} {T : Finset ℕ} {wp : ℕ} {σ σ' : Regs}
    (h : CFrame n H0 T wp σ σ') (hH : 128 ≤ H0) (hwp : 128 ≤ wp) {a : ℕ}
    (ha : a < 22 ∨ (24 ≤ a ∧ a < 27) ∨ (90 ≤ a ∧ a < 128)) : σ' a = σ a :=
  h a (by omega) (fun v _ => by omega) (by omega) (by omega)

theorem CFrame.stat {n H0 k j lo hi : ℕ} {T : Finset ℕ} {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ}
    {wp : ℕ} {σ σ' : Regs} (h : CFrame n H0 T wp σ σ') (s : Stat n H0 k j lo hi T adj fl dF σ)
    (hT : ∀ v ∈ T, v < n) (hc : T.card ≤ n) (hH : 128 ≤ H0) (hlo : H0 + 15 * n + 8 ≤ lo)
    (hwp : H0 + 13 * n ≤ wp) (hwp' : wp + 2 * T.card ≤ lo) :
    Stat n H0 k j lo hi T adj fl dF σ' := by
  refine s.frame hT hH hlo (fun a ha => h.reg hH (by omega) (by omega)) (fun a ha => ?_)
  refine h a (by omega) (fun v hv => ?_) (by omega) (by omega)
  have := hT v hv
  omega

/-! ## Initial regions -/

theorem initCov_spec (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ) {ql : List ℕ} (Q : QMem n H0 j pr dep T ql σ)
    (hql : ql.toFinset = T) (hup : ∀ v ∈ T, σ (H0 + 6 * n + v) = 0) :
    Runs V initCov σ (fun t σ' => t ≤ 25 * T.card + 5 ∧ (∀ wp, CFrame n H0 T wp σ σ') ∧
      (∀ a, (H0 + 3 * n ≤ a ∧ a < H0 + 6 * n) ∨ (H0 + 9 * n ≤ a ∧ a < H0 + 10 * n) ∨
        (H0 + 11 * n ≤ a ∧ a < H0 + 13 * n) ∨ a = 31 ∨ a = 22 ∨ a = 23 → σ' a = σ a) ∧
      ∃ cov up rep sz top qc, UF T pr cov up rep sz top ∧
        UMem n H0 T pr dep σ' cov up sz top qc ∧
        fam cov rep = init T (fun v => dF v ≤ k)) := by
  have g := M.inst
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hlo := M.lo_le
  have h3 := S.cn.r3
  have hlen : ql.length = T.card := by
    rw [← hql, List.toFinset_card_of_nodup Q.nodup]
  have hmemT : ∀ v, v ∈ ql ↔ v ∈ T := fun v => by rw [← hql, List.mem_toFinset]
  unfold initCov
  refine r_seq (r_const (by simp) ?_)
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = update (update σ 32 0) 41 0 := ⟨_, rfl⟩
  rw [← hσ1]
  have k1 : ∀ a, a ≠ 32 → a ≠ 41 → σ1 a = σ a := by
    intro a h1 h2
    rw [hσ1, update_of_ne h2, update_of_ne h1]
  refine r_whileP (fun p τ => (∀ a, (a < 32 ∨ (36 ≤ a ∧ a < 41) ∨ 71 ≤ a) →
        (∀ v ∈ T, a ≠ H0 + 6 * n + v ∧ a ≠ H0 + 7 * n + v ∧ a ≠ H0 + 8 * n + v) →
        (a < H0 + 10 * n ∨ H0 + 11 * n ≤ a) → τ a = σ a) ∧
      ∃ i cov up rep sz top qc, i ≤ ql.length ∧ τ 32 = (i : ℤ) ∧ UF T pr cov up rep sz top ∧
        UMem n H0 T pr dep τ cov up sz top qc ∧ (∀ v ∈ cov, rep v = v) ∧
        (∀ v, v ∈ cov ↔ v ∈ ql.take i ∧ dF v ≤ k) ∧ 20 * (ql.length - i) ≤ p)
    (20 * ql.length) ?_ ?_ ?_
  · refine ⟨fun a h1 _ _ => k1 a (by omega) (by omega), 0, ∅, id, id, id, id, [], by omega,
      by rw [hσ1]; simp, UF.empty .., ?_, by simp, by simp, by omega⟩
    constructor
    · intro v hv
      have := g.sub v hv
      rw [k1 _ (by omega) (by omega), hup v hv]
      simp
    · simp
    · simp
    · intro v hv
      have := g.sub v hv
      rw [k1 _ (by omega) (by omega)]
      exact Q.par v ((hmemT v).2 hv)
    · intro v hv
      have := g.sub v hv
      rw [k1 _ (by omega) (by omega)]
      exact Q.dp v ((hmemT v).2 hv)
    · simp
    · rw [hσ1, update_self]; simp
    · simp
    · simp
  · rintro p τ ⟨fτ, i, cov, up, rep, sz, top, qc, hi', h32, u, m, hrep, hcov, hp⟩ hlt
    have t31 : τ 31 = (ql.length : ℤ) := by
      rw [fτ 31 (by omega) (fun v _ => by omega) (by omega)]; exact Q.cnt
    have hilt : i < ql.length := by
      rw [h32, t31] at hlt; exact_mod_cast hlt
    obtain ⟨v, hv⟩ : ∃ v, v = ql[i]'hilt := ⟨_, rfl⟩
    have hvq : v ∈ ql := hv ▸ List.getElem_mem hilt
    have hvT := (hmemT v).1 hvq
    have hvn := g.sub v hvT
    have hin : i < n := by omega
    have creg : ∀ a, a < 32 → τ a = σ a := fun a ha =>
      fτ a (by omega) (fun v _ => by omega) (by omega)
    have t14 : τ 14 = ((H0 + 9 * n : ℕ) : ℤ) := by rw [creg 14 (by omega)]; exact S.cn.r14
    have t7 : τ 7 = ((H0 + 2 * n : ℕ) : ℤ) := by rw [creg 7 (by omega)]; exact S.cn.r7
    have t24 : τ 24 = (k : ℤ) := by rw [creg 24 (by omega)]; exact S.cn.r24
    have t3 : τ 3 = ((1 : ℕ) : ℤ) := by rw [creg 3 (by omega)]; exact h3
    have eq : τ (H0 + 9 * n + i) = (v : ℤ) := by
      rw [fτ _ (by omega) (fun w hw => by have := g.sub w hw; omega) (by omega), Q.q i hilt, hv]
    have ed : τ (H0 + 2 * n + v) = (dF v : ℤ) := by
      rw [fτ _ (by omega) (fun w hw => by have := g.sub w hw; omega) (by omega)]
      exact S.d v hvT
    have hvtake : v ∉ ql.take i := by
      have h := Q.nodup
      rw [← List.take_append_drop i ql, List.nodup_append] at h
      intro hm
      refine h.2.2 v hm v ?_ rfl
      rw [List.drop_eq_getElem_cons hilt, ← hv]; exact List.mem_cons_self
    have htake : ql.take (i + 1) = ql.take i ++ [v] := by
      rw [List.take_succ_eq_append_getElem hilt, ← hv]
    have hvc : v ∉ cov := fun h => hvtake ((hcov v).1 h).1
    unfold initBody
    refine r_seq (r_addN (H0 + 9 * n) i t14 h32 (by omega) ?_)
    refine r_seq (r_loadN (H0 + 9 * n + i) (v : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, eq]) ?_)
    refine r_seq (r_addN (H0 + 2 * n) v (by simp (disch := omega) only [update_of_ne, t7])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + 2 * n + v) (dF v : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, ed]) ?_)
    obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update (update (update (update τ 34 ((H0 + 9 * n + i : ℕ) : ℤ))
        33 (v : ℤ)) 34 ((H0 + 2 * n + v : ℕ) : ℤ)) 35 (dF v : ℤ) := ⟨_, rfl⟩
    rw [← hτ1]
    have e1 : ∀ a, a < 33 ∨ 36 ≤ a → τ1 a = τ a := by
      intro a ha
      rw [hτ1]
      simp (disch := omega) only [update_of_ne]
    have q35 : τ1 35 = (dF v : ℤ) := by rw [hτ1, update_self]
    have q33 : τ1 33 = (v : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q24 : τ1 24 = (k : ℤ) := by rw [e1 24 (by omega)]; exact t24
    have m1 : UMem n H0 T pr dep τ1 cov up sz top qc :=
      m.frame g.sub u.sub (le_trans (m.len_le u.sub) hTn) hH (e1 41 (by omega))
        (fun a h1 _ _ => e1 a (by omega))
    have c1 : Const n H0 k τ1 := S.cn.frame (fun a ha => by
      rw [e1 a (by omega), creg a (by omega)])
    have hif : Runs V (.ifle 35 24 (.seq (.copy 61 33) cover) .skip) τ1 (fun t σ' => t ≤ 13 ∧
        (∀ a, (a < 32 ∨ (36 ≤ a ∧ a < 41) ∨ 71 ≤ a) →
          (∀ v ∈ T, a ≠ H0 + 6 * n + v ∧ a ≠ H0 + 7 * n + v ∧ a ≠ H0 + 8 * n + v) →
          (a < H0 + 10 * n ∨ H0 + 11 * n ≤ a) → σ' a = τ1 a) ∧ σ' 32 = τ1 32 ∧ σ' 3 = τ1 3 ∧
        ∃ cov' up' rep' sz' top' qc', UF T pr cov' up' rep' sz' top' ∧
          UMem n H0 T pr dep σ' cov' up' sz' top' qc' ∧ (∀ v ∈ cov', rep' v = v) ∧
          (∀ w, w ∈ cov' ↔ w ∈ ql.take (i + 1) ∧ dF w ≤ k)) := by
      refine r_ifle (fun hle => ?_) (fun hle => ?_)
      · have hd : dF v ≤ k := by
          rw [q35, q24] at hle; exact_mod_cast hle
        refine r_seq (r_copy ?_)
        rw [q33]
        have c2 : Const n H0 k (update τ1 61 (v : ℤ)) :=
          c1.frame (fun a ha => by simp (disch := omega) only [update_of_ne])
        have m2 : UMem n H0 T pr dep (update τ1 61 (v : ℤ)) cov up sz top qc :=
          m1.frame g.sub u.sub (le_trans (m1.len_le u.sub) hTn) hH
            (by simp (disch := omega) only [update_of_ne])
            (fun a h1 _ _ => by simp (disch := omega) only [update_of_ne])
        refine r_mono (cover_spec g c2 u m2 hvT hvc (update_self ..)) ?_
        rintro t σ' ⟨ht, m', f', k'⟩
        obtain ⟨u', _, _, _⟩ := u.cover hvT hvc
        refine ⟨by omega, ?_, ?_, ?_, _, _, _, _, _, _, u', m', ?_, ?_⟩
        · intro a h1 h2 h3'
          by_cases ha : a < 41 ∨ 71 ≤ a
          · rw [f' a ha h2 h3', update_of_ne (by omega)]
          · omega
        · rw [k' 32 (by omega), update_of_ne (by omega)]
        · rw [k' 3 (by omega), update_of_ne (by omega)]
        · intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw
          · exact update_self ..
          · rw [update_of_ne (fun (e : w = v) => hvc (e ▸ hw))]; exact hrep w hw
        · intro w
          rw [Finset.mem_insert, hcov, htake, List.mem_append, List.mem_singleton]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Or.inr rfl, hd⟩
            · exact ⟨Or.inl h1, h2⟩
          · rintro ⟨h1 | h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl h1
      · have hd : ¬ dF v ≤ k := by
          rw [q35, q24] at hle; exact_mod_cast hle
        refine r_skip ⟨by omega, fun _ _ _ _ => rfl, rfl, rfl, cov, up, rep, sz, top, qc, u, m1,
          hrep, fun w => ?_⟩
        rw [hcov, htake, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact ⟨h1, h2⟩
          · exact absurd (h1 ▸ h2) hd
    refine r_seq (r_mono hif ?_)
    rintro t σ' ⟨ht, f', e32', e3', cov', up', rep', sz', top', qc', u', m', hrep', hcov'⟩
    have s32 : σ' 32 = (i : ℤ) := by rw [e32', e1 32 (by omega)]; exact h32
    have s3 : σ' 3 = ((1 : ℕ) : ℤ) := by rw [e3', e1 3 (by omega)]; exact t3
    refine r_addN i 1 s32 s3 (by omega) ?_
    have m'' : UMem n H0 T pr dep (update σ' 32 ((i + 1 : ℕ) : ℤ)) cov' up' sz' top' qc' :=
      m'.frame g.sub u'.sub (le_trans (m'.len_le u'.sub) hTn) hH
        (by rw [update_of_ne (by omega)]) (fun a h1 _ _ => by rw [update_of_ne (by omega)])
    refine ⟨20 * (ql.length - (i + 1)), ⟨?_, i + 1, cov', up', rep', sz', top', qc', by omega,
      update_self .., u', m'', hrep', hcov', le_rfl⟩, by omega⟩
    intro a h1 h2 h3'
    rw [update_of_ne (by omega), f' a h1 h2 h3', e1 a (by omega)]
    exact fτ a h1 h2 h3'
  · rintro t p τ ⟨fτ, i, cov, up, rep, sz, top, qc, hi', h32, u, m, hrep, hcov, hp⟩ hnlt ht
    have t31 : τ 31 = (ql.length : ℤ) := by
      rw [fτ 31 (by omega) (fun v _ => by omega) (by omega)]; exact Q.cnt
    have hi : i = ql.length := by
      rw [h32, t31] at hnlt
      have : ¬ i < ql.length := by exact_mod_cast hnlt
      omega
    refine ⟨by omega, ?_, fun a ha => fτ a (by omega)
      (fun v hv => by have := g.sub v hv; omega) (by omega), cov, up, rep, sz, top, qc, u, m, ?_⟩
    · intro wp a h1 h2 h3 _
      refine fτ a (by omega) (fun v hv => ?_) (by omega)
      have := h2 v hv
      exact ⟨this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩
    · rw [fam_id cov rep hrep]
      unfold init
      congr 1
      ext w
      rw [hcov, hi, List.take_length, Finset.mem_filter, hmemT]

theorem r_assoc {V : ℕ} {a b c : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (h : Runs V (.seq (.seq a b) c) σ Q) : Runs V (.seq a (.seq b c)) σ Q := by
  obtain ⟨k, σ', e, hQ⟩ := h
  cases e with
  | seq _ _ _ σ1 _ k1 k2 hab hc =>
    cases hab with
    | seq _ _ _ σ0 _ k0 k3 ha hb =>
      refine ⟨k0 + (k3 + k2), σ', .seq _ _ _ _ _ _ _ ha (.seq _ _ _ _ _ _ _ hb hc), ?_⟩
      rwa [← Nat.add_assoc]

/-- Only registers `41 … 76`, the union-find cells of nodes of `T` and the cover queue change. -/
def PFrame (n H0 : ℕ) (T : Finset ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, (a < 41 ∨ 77 ≤ a) →
    (∀ v ∈ T, a ≠ H0 + 6 * n + v ∧ a ≠ H0 + 7 * n + v ∧ a ≠ H0 + 8 * n + v) →
    (a < H0 + 10 * n ∨ H0 + 11 * n ≤ a) → σ' a = σ a

theorem PFrame.refl (n H0 : ℕ) (T : Finset ℕ) (σ : Regs) : PFrame n H0 T σ σ :=
  fun _ _ _ _ => rfl

theorem PFrame.trans {n H0 : ℕ} {T : Finset ℕ} {σ σ₁ σ₂ : Regs} (h1 : PFrame n H0 T σ σ₁)
    (h2 : PFrame n H0 T σ₁ σ₂) : PFrame n H0 T σ σ₂ :=
  fun a x y z => (h2 a x y z).trans (h1 a x y z)

theorem UFrame.pframe {n H0 : ℕ} {T : Finset ℕ} {σ σ' : Regs} (h : UFrame n H0 T σ σ') :
    PFrame n H0 T σ σ' := fun a x y z => h a (by omega) y z

theorem PFrame.core {n H0 : ℕ} {T : Finset ℕ} {wp : ℕ} {σ σ' : Regs}
    (h : PFrame n H0 T σ σ') : CFrame n H0 T wp σ σ' := by
  intro a h1 h2 h3 _
  refine h a (by omega) (fun v hv => ?_) (by omega)
  have := h2 v hv
  exact ⟨this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩

/-- The cells of the search and of the member lists are not touched. -/
def Pres (n H0 : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, (H0 + 3 * n ≤ a ∧ a < H0 + 6 * n) ∨ (H0 + 9 * n ≤ a ∧ a < H0 + 10 * n) ∨
    (H0 + 11 * n ≤ a ∧ a < H0 + 13 * n) ∨ a = 31 → σ' a = σ a

theorem PFrame.pres {n H0 : ℕ} {T : Finset ℕ} {σ σ' : Regs} (h : PFrame n H0 T σ σ')
    (hT : ∀ v ∈ T, v < n) (hH : 128 ≤ H0) : Pres n H0 σ σ' := by
  intro a ha
  exact h a (by omega) (fun v hv => by have := hT v hv; omega) (by omega)

/-! ## The queue of covered nodes -/

/-- The work for the node `v`. -/
def pw (n : ℕ) (adj : ℕ → List ℕ) (v : ℕ) : ℕ := (adj v).length * (mc n + 30) + 20

/-- The state of the main loop: a union-find state reachable from the initial regions. -/
structure PState (n H0 : ℕ) (T : Finset ℕ) (pr dep : ℕ → ℕ) (adj : ℕ → List ℕ)
    (path : ℕ → ℕ → Finset ℕ) (Q0 : Finset (Finset ℕ)) (σ : Regs) (cov : Finset ℕ)
    (up rep sz top : ℕ → ℕ) (qc : List ℕ) : Prop where
  uf : UF T pr cov up rep sz top
  mem : UMem n H0 T pr dep σ cov up sz top qc
  reach : Relation.ReflTransGen (Step adj path) Q0 (fam cov rep)

/-- The scan of the neighbours of the covered node `u`. -/
theorem scan_spec (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ)
    (hst : ∀ v < n, σ (H0 + 3 * n + v) = (j : ℤ) ↔ v ∈ T) {Q0 : Finset (Finset ℕ)}
    {cov0 : Finset ℕ} {up0 rep0 sz0 top0 : ℕ → ℕ} {qc0 : List ℕ}
    (P0 : PState n H0 T pr dep adj path Q0 σ cov0 up0 rep0 sz0 top0 qc0)
    {u : ℕ} (hu : u ∈ cov0) (h72 : σ 72 = (u : ℤ))
    (h73 : LList σ lo hi (σ 73) (adj u)) :
    Runs V (.whilelt 19 73 scanBody) σ (fun t σ' => PFrame n H0 T σ σ' ∧
      σ' 71 = σ 71 ∧ (∀ v < n, σ' (H0 + 3 * n + v) = σ (H0 + 3 * n + v)) ∧
      ∃ cov up rep sz top qc,
        PState n H0 T pr dep adj path Q0 σ' cov up rep sz top qc ∧ cov0 ⊆ cov ∧ qc0 <+: qc ∧
        (∀ a ∈ cov0, ∀ b ∈ cov0, rep0 a = rep0 b → rep a = rep b) ∧
        (∀ w ∈ adj u, w ∈ cov0 → rep u = rep w) ∧
        t + mc n * pot T cov up ≤ mc n * pot T cov0 up0 + (adj u).length * (mc n + 30) + 1) := by
  have g := M.inst
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hlo := M.lo_le
  have hhi := M.hi_le
  have huT := P0.uf.sub hu
  have hun := g.sub u huT
  refine r_whileP (fun p τ => PFrame n H0 T σ τ ∧ (∀ a, a < 41 ∨ a = 71 ∨ a = 72 → τ a = σ a) ∧
      (∀ v < n, τ (H0 + 3 * n + v) = σ (H0 + 3 * n + v)) ∧
      (∀ a, lo ≤ a → a < hi → τ a = σ a) ∧
      ∃ done todo cov up rep sz top qc, adj u = done ++ todo ∧ LList τ lo hi (τ 73) todo ∧
        PState n H0 T pr dep adj path Q0 τ cov up rep sz top qc ∧ cov0 ⊆ cov ∧ qc0 <+: qc ∧
        (∀ a ∈ cov0, ∀ b ∈ cov0, rep0 a = rep0 b → rep a = rep b) ∧
        (∀ w ∈ done, w ∈ cov0 → rep u = rep w) ∧
        todo.length * (mc n + 30) + mc n * pot T cov up ≤ p)
    ((adj u).length * (mc n + 30) + mc n * pot T cov0 up0) ?_ ?_ ?_
  · refine ⟨PFrame.refl _ _ _ _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      [], adj u, cov0, up0, rep0, sz0, top0, qc0, rfl, h73, P0, Finset.Subset.refl _,
      List.prefix_refl _, fun _ _ _ _ h => h, by simp, le_rfl⟩
  · rintro p τ ⟨fc, fr, fst, fheap, done, todo, cov, up, rep, sz, top, qc, hsplit, hl, P, hsub,
      hpre, hco, hdone, hp⟩ hlt
    have t19 : τ 19 = 0 := by rw [fr 19 (by omega)]; exact S.cn.r19
    cases todo with
    | nil =>
      simp only [LList] at hl
      rw [t19, hl] at hlt
      exact absurd hlt (lt_irrefl _)
    | cons w rest =>
      obtain ⟨a, ha, hloa, hahi, haw, hrest⟩ := hl
      have hw : w ∈ adj u := by rw [hsplit]; simp
      have hwn := M.adj_lt u huT w hw
      have hsplit' : adj u = (done ++ [w]) ++ rest := by rw [hsplit]; simp
      have t3 : τ 3 = ((1 : ℕ) : ℤ) := by rw [fr 3 (by omega)]; exact S.cn.r3
      have t8 : τ 8 = ((H0 + 3 * n : ℕ) : ℤ) := by rw [fr 8 (by omega)]; exact S.cn.r8
      have t11 : τ 11 = ((H0 + 6 * n : ℕ) : ℤ) := by rw [fr 11 (by omega)]; exact S.cn.r11
      have t20 : τ 20 = (j : ℤ) := by rw [fr 20 (by omega)]; exact S.r20
      have t72 : τ 72 = (u : ℤ) := by rw [fr 72 (by omega)]; exact h72
      have est : τ (H0 + 3 * n + w) = σ (H0 + 3 * n + w) := fst w hwn
      -- after the test, `u` and `w` are merged if `w` is covered
      have hif : Runs V (.seq (.load 74 73) <| .seq (.add 75 8 74) <| .seq (.load 76 75) <|
          .ifle 76 20 (.ifle 20 76
            (.seq (.add 75 11 74) <| .seq (.load 76 75) <|
              .ifle 76 19 .skip (.seq (.copy 50 72) <| .seq (.copy 51 74) merge)) .skip) .skip) τ
          (fun t σ' => PFrame n H0 T τ σ' ∧
            (∀ b, b < 41 ∨ b = 71 ∨ b = 72 ∨ b = 73 → σ' b = τ b) ∧
            (∀ v < n, σ' (H0 + 3 * n + v) = τ (H0 + 3 * n + v)) ∧
            (∀ b, lo ≤ b → b < hi → σ' b = τ b) ∧
            ∃ cov' up' rep' sz' top' qc',
              PState n H0 T pr dep adj path Q0 σ' cov' up' rep' sz' top' qc' ∧ cov ⊆ cov' ∧
              qc <+: qc' ∧ (∀ a ∈ cov, ∀ b ∈ cov, rep a = rep b → rep' a = rep' b) ∧
              (w ∈ cov0 → rep' u = rep' w) ∧
              t + mc n * pot T cov' up' ≤ mc n * pot T cov up + mc n + 20) := by
        refine r_seq (r_loadN a (w : ℤ) ha haw ?_)
        refine r_seq (r_addN (H0 + 3 * n) w (by simp (disch := omega) only [update_of_ne, t8])
          (by simp (disch := omega) only [update_self]) (by omega) ?_)
        refine r_seq (r_loadN (H0 + 3 * n + w) (σ (H0 + 3 * n + w)) (update_self ..)
          (by simp (disch := omega) only [update_of_ne, est]) ?_)
        obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update (update (update τ 74 (w : ℤ)) 75
            ((H0 + 3 * n + w : ℕ) : ℤ)) 76 (σ (H0 + 3 * n + w)) := ⟨_, rfl⟩
        rw [← hτ1]
        have k1 : ∀ b, b < 74 ∨ 77 ≤ b → τ1 b = τ b := by
          intro b hb
          rw [hτ1]
          simp (disch := omega) only [update_of_ne]
        have q76 : τ1 76 = σ (H0 + 3 * n + w) := by rw [hτ1, update_self]
        have q74 : τ1 74 = (w : ℤ) := by
          rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
        have q20 : τ1 20 = (j : ℤ) := by rw [k1 20 (by omega)]; exact t20
        have c1 : PFrame n H0 T τ τ1 := fun b h1 _ _ => k1 b (by omega)
        have P1 : PState n H0 T pr dep adj path Q0 τ1 cov up rep sz top qc :=
          ⟨P.uf, P.mem.frame g.sub P.uf.sub (le_trans (P.mem.len_le P.uf.sub) hTn) hH
            (k1 41 (by omega)) (fun b h1 _ _ => k1 b (by omega)), P.reach⟩
        -- the case in which nothing is done
        have hnone : (w ∈ cov0 → rep u = rep w) → ∀ (σ' : Regs), (∀ b, b ≠ 75 → b ≠ 76 →
              σ' b = τ1 b) → ∀ t ≤ 20, PFrame n H0 T τ σ' ∧
            (∀ b, b < 41 ∨ b = 71 ∨ b = 72 ∨ b = 73 → σ' b = τ b) ∧
            (∀ v < n, σ' (H0 + 3 * n + v) = τ (H0 + 3 * n + v)) ∧
            (∀ b, lo ≤ b → b < hi → σ' b = τ b) ∧
            ∃ cov' up' rep' sz' top' qc',
              PState n H0 T pr dep adj path Q0 σ' cov' up' rep' sz' top' qc' ∧ cov ⊆ cov' ∧
              qc <+: qc' ∧ (∀ a ∈ cov, ∀ b ∈ cov, rep a = rep b → rep' a = rep' b) ∧
              (w ∈ cov0 → rep' u = rep' w) ∧
              t + mc n * pot T cov' up' ≤ mc n * pot T cov up + mc n + 20 := by
          intro hw0 σ' k' t ht
          have k2 : ∀ b, b < 74 ∨ 77 ≤ b → σ' b = τ b := fun b hb => by
            rw [k' b (by omega) (by omega), k1 b hb]
          refine ⟨fun b h1 _ _ => k2 b (by omega), fun b hb => k2 b (by omega),
            fun v hv => k2 _ (by omega), fun b h1 h2 => k2 b (by omega), cov, up, rep, sz, top, qc,
            ⟨P.uf, P.mem.frame g.sub P.uf.sub (le_trans (P.mem.len_le P.uf.sub) hTn) hH
              (k2 41 (by omega)) (fun b h1 _ _ => k2 b (by omega)), P.reach⟩,
            Finset.Subset.refl _, List.prefix_refl _, fun _ _ _ _ h => h, hw0, by omega⟩
        have hnotT : σ (H0 + 3 * n + w) ≠ (j : ℤ) → w ∈ cov0 → rep u = rep w := by
          intro h h0
          exact absurd ((hst w hwn).2 (P0.uf.sub h0)) h
        refine r_ifle (fun h1 => ?_) (fun h1 => ?_)
        swap
        · refine r_skip (hnone (hnotT (fun e => ?_)) τ1 (fun _ _ _ => rfl) _ (by omega))
          rw [q76, q20, e] at h1
          exact h1 le_rfl
        refine r_ifle (fun h2 => ?_) (fun h2 => ?_)
        swap
        · refine r_skip (hnone (hnotT (fun e => ?_)) τ1 (fun _ _ _ => rfl) _ (by omega))
          rw [q76, q20, e] at h2
          exact h2 le_rfl
        have hwj : σ (H0 + 3 * n + w) = (j : ℤ) := by
          rw [q76, q20] at h1
          rw [q76, q20] at h2
          omega
        have hwT : w ∈ T := (hst w hwn).1 hwj
        have q11 : τ1 11 = ((H0 + 6 * n : ℕ) : ℤ) := by rw [k1 11 (by omega)]; exact t11
        have q19 : τ1 19 = 0 := by rw [k1 19 (by omega)]; exact t19
        have eup : τ1 (H0 + 6 * n + w) = if w ∈ cov then ((up w + 1 : ℕ) : ℤ) else 0 :=
          P1.mem.up_mem w hwT
        refine r_seq (r_addN (H0 + 6 * n) w q11 q74 (by omega) ?_)
        refine r_seq (r_loadN (H0 + 6 * n + w) (if w ∈ cov then ((up w + 1 : ℕ) : ℤ) else 0)
          (update_self ..) (by simp (disch := omega) only [update_of_ne, eup]) ?_)
        obtain ⟨τ2, hτ2⟩ : ∃ τ2, τ2 = update (update τ1 75 ((H0 + 6 * n + w : ℕ) : ℤ)) 76
            (if w ∈ cov then ((up w + 1 : ℕ) : ℤ) else 0) := ⟨_, rfl⟩
        rw [← hτ2]
        have k2 : ∀ b, b ≠ 75 → b ≠ 76 → τ2 b = τ1 b := by
          intro b h1 h2
          rw [hτ2, update_of_ne h2, update_of_ne h1]
        have r76 : τ2 76 = if w ∈ cov then ((up w + 1 : ℕ) : ℤ) else 0 := by rw [hτ2, update_self]
        have r19 : τ2 19 = 0 := by rw [k2 19 (by omega) (by omega)]; exact q19
        refine r_ifle (fun h3 => ?_) (fun h3 => ?_)
        · have hwc : w ∉ cov := by
            intro h
            rw [r76, r19, if_pos h] at h3
            omega
          exact r_skip (hnone (fun h0 => absurd (hsub h0) hwc) τ2 k2 _ (by omega))
        have hwc : w ∈ cov := by
          by_contra h
          rw [r76, r19, if_neg h] at h3
          exact h3 le_rfl
        refine r_seq (r_copy ?_)
        refine r_seq (r_copy ?_)
        have r72 : τ2 72 = (u : ℤ) := by
          rw [k2 72 (by omega) (by omega), k1 72 (by omega)]; exact t72
        have r74 : (update τ2 50 (τ2 72)) 74 = (w : ℤ) := by
          rw [update_of_ne (by omega), k2 74 (by omega) (by omega)]; exact q74
        rw [r74, r72]
        obtain ⟨τ3, hτ3⟩ : ∃ τ3, τ3 = update (update τ2 50 (u : ℤ)) 51 (w : ℤ) := ⟨_, rfl⟩
        rw [← hτ3]
        have k3 : ∀ b, b < 50 ∨ (52 ≤ b ∧ b < 74) ∨ 77 ≤ b → τ3 b = τ b := by
          intro b hb
          rw [hτ3, update_of_ne (by omega), update_of_ne (by omega), k2 b (by omega) (by omega),
            k1 b (by omega)]
        have c3 : Const n H0 k τ3 :=
          S.cn.frame (fun b hb => by rw [k3 b (by omega), fr b (by omega)])
        have m3 : UMem n H0 T pr dep τ3 cov up sz top qc :=
          P.mem.frame g.sub P.uf.sub (le_trans (P.mem.len_le P.uf.sub) hTn) hH
            (k3 41 (by omega)) (fun b h1 _ _ => k3 b (by omega))
        have f13 : PFrame n H0 T τ τ3 := by
          intro b h1 _ _
          by_cases hb : b = 50 ∨ b = 51 ∨ b = 74 ∨ b = 75 ∨ b = 76
          · omega
          · exact k3 b (by omega)
        refine r_mono (merge_spec g M.path c3 P.uf m3 (hsub hu) hwc hw
          (by rw [hτ3]; simp (disch := omega) only [update_of_ne, update_self])
          (by rw [hτ3, update_self])) ?_
        rintro t σ' ⟨f', cov', up', rep', sz', top', qc', u', m', hs', hp', hco', hxy, hreach, ht⟩
        have hk : ∀ b, b < 41 ∨ b = 71 ∨ b = 72 ∨ b = 73 → σ' b = τ b := by
          intro b hb
          rw [f'.reg hH (by omega), k3 b (by omega)]
        refine ⟨f13.trans f'.pframe, hk, ?_, ?_, cov', up', rep', sz', top', qc',
          ⟨u', m', P.reach.trans hreach⟩, hs', hp', hco', fun _ => hxy, by omega⟩
        · intro v hv
          rw [f' _ (by omega) (fun x hx => by have := g.sub x hx; omega) (by omega)]
          exact k3 _ (by omega)
        · intro b h1 h2
          rw [f' _ (by omega) (fun x hx => by have := g.sub x hx; omega) (by omega)]
          exact k3 _ (by omega)
      unfold scanBody
      have four : ∀ (a b c d e : Stmt) (σ : Regs) (R : ℕ → Regs → Prop),
          Runs V (.seq a (.seq b (.seq c d))) σ (fun k1 σ1 => Runs V e σ1
            (fun k2 σ2 => R (k1 + k2) σ2)) → Runs V (.seq a (.seq b (.seq c (.seq d e)))) σ R := by
        intro a b c d e σ R h
        have h' := r_seq (Q := R) h
        replace h' := r_assoc h'
        obtain ⟨k, σ', ex, hR⟩ := h'
        cases ex with
        | seq _ _ _ _ _ k1 k2 h1 h2 =>
          replace h2 := r_assoc (Q := fun t s => R (k1 + t) s) ⟨k2, _, h2, hR⟩
          obtain ⟨k3, s3, ex3, hR3⟩ := h2
          cases ex3 with
          | seq _ _ _ _ _ k4 k5 h4 h5 =>
            replace h5 := r_assoc (Q := fun t s => R (k1 + (k4 + t)) s) ⟨k5, _, h5, hR3⟩
            obtain ⟨k6, s6, ex6, hR6⟩ := h5
            exact ⟨_, _, .seq _ _ _ _ _ _ _ h1 (.seq _ _ _ _ _ _ _ h4 ex6), hR6⟩
      refine four _ _ _ _ _ _ _ (r_mono hif ?_)
      rintro t σ' ⟨fc', hk, hst', hheap', cov', up', rep', sz', top', qc', P', hs', hp', hco',
        hw', ht⟩
      have s73 : σ' 73 = (a : ℤ) := by rw [hk 73 (by omega)]; exact ha
      have s3 : σ' 3 = ((1 : ℕ) : ℤ) := by rw [hk 3 (by omega)]; exact t3
      refine r_seq (r_addN a 1 s73 s3 (by omega) ?_)
      refine r_loadN (a + 1) (σ' (a + 1)) (update_self ..)
        (by simp (disch := omega) only [update_of_ne]) ?_
      obtain ⟨σ2, hσ2⟩ : ∃ σ2, σ2 = update (update σ' 75 ((a + 1 : ℕ) : ℤ)) 73 (σ' (a + 1)) :=
        ⟨_, rfl⟩
      rw [← hσ2]
      have k2 : ∀ b, b ≠ 75 → b ≠ 73 → σ2 b = σ' b := by
        intro b h1 h2
        rw [hσ2, update_of_ne h2, update_of_ne h1]
      have f2 : PFrame n H0 T σ' σ2 := fun b h1 _ _ => k2 b (by omega) (by omega)
      have P2 : PState n H0 T pr dep adj path Q0 σ2 cov' up' rep' sz' top' qc' :=
        ⟨P'.uf, P'.mem.frame g.sub P'.uf.sub (le_trans (P'.mem.len_le P'.uf.sub) hTn) hH
          (k2 41 (by omega) (by omega)) (fun b h1 _ _ => k2 b (by omega) (by omega)), P'.reach⟩
      refine ⟨rest.length * (mc n + 30) + mc n * pot T cov' up',
        ⟨(fc.trans fc').trans f2, ?_, ?_, ?_, done ++ [w], rest, cov',
          up', rep', sz', top', qc', hsplit', ?_, P2, hsub.trans hs', hpre.trans hp', ?_, ?_,
          le_rfl⟩, ?_⟩
      · intro b hb
        rw [k2 b (by omega) (by omega), hk b (by omega)]; exact fr b hb
      · intro v hv
        rw [k2 _ (by omega) (by omega), hst' v hv]; exact fst v hv
      · intro b h1 h2
        rw [k2 b (by omega) (by omega), hheap' b h1 h2]; exact fheap b h1 h2
      · have e73 : σ2 73 = σ' (a + 1) := by rw [hσ2, update_self]
        rw [e73, hheap' (a + 1) (by omega) (by omega)]
        refine hrest.mono le_rfl (fun b h1 h2 => ?_)
        rw [k2 b (by omega) (by omega), hheap' b h1 h2]
      · intro x hx y hy e
        exact hco' x (hsub hx) y (hsub hy) (hco x hx y hy e)
      · intro x hx h0
        rcases List.mem_append.1 hx with hx | hx
        · exact hco' u (hsub hu) x (hsub h0) (hdone x hx h0)
        · rw [List.mem_singleton] at hx
          subst hx
          exact hw' h0
      · rw [List.length_cons, Nat.add_mul, Nat.one_mul] at hp
        omega
  · rintro t p τ ⟨fc, fr, fst, fheap, done, todo, cov, up, rep, sz, top, qc, hsplit, hl, P, hsub,
      hpre, hco, hdone, hp⟩ hnlt ht
    have t19 : τ 19 = 0 := by rw [fr 19 (by omega)]; exact S.cn.r19
    cases todo with
    | nil =>
      rw [List.append_nil] at hsplit
      refine ⟨fc, fr 71 (by omega), fst, cov, up, rep, sz, top, qc, P, hsub, hpre, hco, ?_, ?_⟩
      · intro w hw
        exact hdone w (hsplit ▸ hw)
      · omega
    | cons w rest =>
      obtain ⟨a, ha, hloa, _⟩ := hl
      rw [t19, ha] at hnlt
      exact absurd (show (0 : ℤ) < (a : ℤ) by omega) hnlt

theorem process_spec (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ)
    (hst : ∀ v < n, σ (H0 + 3 * n + v) = (j : ℤ) ↔ v ∈ T) {Q0 : Finset (Finset ℕ)}
    {cov0 : Finset ℕ} {up0 rep0 sz0 top0 : ℕ → ℕ} {qc0 : List ℕ}
    (P0 : PState n H0 T pr dep adj path Q0 σ cov0 up0 rep0 sz0 top0 qc0) :
    Runs V process σ (fun t σ' => t ≤ (∑ v ∈ T, pw n adj v) + 2 * T.card * mc n + 5 ∧
      PFrame n H0 T σ σ' ∧ ∃ cov up rep sz top qc,
        PState n H0 T pr dep adj path Q0 σ' cov up rep sz top qc ∧
        Outcome adj path Q0 (fam cov rep)) := by
  have g := M.inst
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hlo := M.lo_le
  have hhi := M.hi_le
  unfold process
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = update σ 71 0 := ⟨_, rfl⟩
  rw [← hσ1]
  have k1 : ∀ a, a ≠ 71 → σ1 a = σ a := fun a ha => by rw [hσ1, update_of_ne ha]
  have f1 : PFrame n H0 T σ σ1 := fun a h1 _ _ => k1 a (by omega)
  have P1 : PState n H0 T pr dep adj path Q0 σ1 cov0 up0 rep0 sz0 top0 qc0 :=
    ⟨P0.uf, P0.mem.frame g.sub P0.uf.sub (le_trans (P0.mem.len_le P0.uf.sub) hTn) hH
      (k1 41 (by omega)) (fun a h1 _ _ => k1 a (by omega)), P0.reach⟩
  refine r_whileP (fun p τ => PFrame n H0 T σ τ ∧
      (∀ v < n, τ (H0 + 3 * n + v) = σ (H0 + 3 * n + v)) ∧ ∃ (h : ℕ) (cov : Finset ℕ) (up rep sz top : ℕ → ℕ) (qc : List ℕ),
        τ 71 = (h : ℤ) ∧ h ≤ qc.length ∧
        PState n H0 T pr dep adj path Q0 τ cov up rep sz top qc ∧
        (∀ u ∈ qc.take h, ∀ w ∈ adj u, w ∈ qc.take h → rep u = rep w) ∧
        (∑ v ∈ T \ (qc.take h).toFinset, pw n adj v) + mc n * pot T cov up ≤ p)
    ((∑ v ∈ T, pw n adj v) + mc n * pot T cov0 up0) ?_ ?_ ?_
  · refine ⟨f1, fun v _ => k1 _ (by omega), 0, cov0, up0, rep0, sz0, top0, qc0,
      by rw [hσ1, update_self]; simp, by omega, P1, by simp, by simp⟩
  · rintro p τ ⟨fc, fstamp, h, cov, up, rep, sz, top, qc, h71, hh, P, hdone, hp⟩ hlt
    have Sτ := (fc.core (wp := H0 + 13 * n)).stat S g.sub hTn hH hlo (by omega) (by omega)
    have t41 : τ 41 = (qc.length : ℤ) := P.mem.tail
    have hhlt : h < qc.length := by
      rw [h71, t41] at hlt; exact_mod_cast hlt
    obtain ⟨u, hu⟩ : ∃ u, u = qc[h]'hhlt := ⟨_, rfl⟩
    have huq : u ∈ qc := hu ▸ List.getElem_mem hhlt
    have huc := (P.mem.q_set u).1 huq
    have huT := P.uf.sub huc
    have hun := g.sub u huT
    have hqlen := le_trans (P.mem.len_le P.uf.sub) hTn
    have t15 : τ 15 = ((H0 + 10 * n : ℕ) : ℤ) := Sτ.cn.r15
    have t5 : τ 5 = (H0 : ℤ) := Sτ.cn.r5
    have t3 : τ 3 = ((1 : ℕ) : ℤ) := Sτ.cn.r3
    have eq : τ (H0 + 10 * n + h) = (u : ℤ) := by rw [P.mem.q_mem h hhlt, hu]
    unfold procBody
    refine r_seq (r_addN (H0 + 10 * n) h t15 h71 (by omega) ?_)
    refine r_seq (r_loadN (H0 + 10 * n + h) (u : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, eq]) ?_)
    refine r_seq (r_addN H0 u (by simp (disch := omega) only [update_of_ne, t5])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + u) (τ (H0 + u)) (update_self ..)
      (by simp (disch := omega) only [update_of_ne]) ?_)
    obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update (update (update (update τ 72 ((H0 + 10 * n + h : ℕ) : ℤ))
        72 (u : ℤ)) 73 ((H0 + u : ℕ) : ℤ)) 73 (τ (H0 + u)) := ⟨_, rfl⟩
    rw [← hτ1]
    have e1 : ∀ a, a ≠ 72 → a ≠ 73 → τ1 a = τ a := by
      intro a h1 h2
      rw [hτ1]
      simp only [update_of_ne h1, update_of_ne h2]
    have c1 : PFrame n H0 T τ τ1 := fun a h1 _ _ => e1 a (by omega) (by omega)
    have S1 := (c1.core (wp := H0 + 13 * n)).stat Sτ g.sub hTn hH hlo (by omega) (by omega)
    have P1' : PState n H0 T pr dep adj path Q0 τ1 cov up rep sz top qc :=
      ⟨P.uf, P.mem.frame g.sub P.uf.sub hqlen hH (e1 41 (by omega) (by omega))
        (fun a h1 _ _ => e1 a (by omega) (by omega)), P.reach⟩
    have q72 : τ1 72 = (u : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q73 : LList τ1 lo hi (τ1 73) (adj u) := by
      have : τ1 73 = τ1 (H0 + u) := by
        rw [e1 (H0 + u) (by omega) (by omega), hτ1, update_self]
      rw [this]; exact S1.g u huT
    have hst1 : ∀ v < n, τ1 (H0 + 3 * n + v) = (j : ℤ) ↔ v ∈ T := by
      intro v hv
      have : τ1 (H0 + 3 * n + v) = σ (H0 + 3 * n + v) := by
        rw [e1 _ (by omega) (by omega)]
        exact fstamp v hv
      rw [this]; exact hst v hv
    refine r_seq (r_mono (scan_spec M S1 hst1 P1' huc q72 q73) ?_)
    rintro t σ' ⟨fs, e71, est, cov', up', rep', sz', top', qc', P', hsub, hpre, hco, hall, ht⟩
    have s71 : σ' 71 = (h : ℤ) := by rw [e71, e1 71 (by omega) (by omega)]; exact h71
    have S' := (fs.core (wp := H0 + 13 * n)).stat S1 g.sub hTn hH hlo (by omega) (by omega)
    refine r_addN h 1 s71 S'.cn.r3 (by have := hhlt; omega) ?_
    have f2 : PFrame n H0 T σ' (update σ' 71 ((h + 1 : ℕ) : ℤ)) :=
      fun a h1 _ _ => update_of_ne (by omega) ..
    have hqlen' := le_trans (P'.mem.len_le P'.uf.sub) hTn
    have hhlt' : h < qc'.length := lt_of_lt_of_le hhlt hpre.length_le
    have htk : qc'.take h = qc.take h := by
      obtain ⟨ext, he⟩ := hpre
      rw [← he, List.take_append_of_le_length (by omega)]
    have hu' : qc'[h]'hhlt' = u := by
      rw [hu]
      exact (List.IsPrefix.getElem hpre hhlt).symm
    have htake : qc'.take (h + 1) = qc.take h ++ [u] := by
      rw [List.take_succ_eq_append_getElem hhlt', htk, hu']
    have hunot : u ∉ qc.take h := by
      have hnd := P.mem.q_nodup
      rw [← List.take_append_drop h qc, List.nodup_append] at hnd
      intro hm
      refine hnd.2.2 u hm u ?_ rfl
      rw [List.drop_eq_getElem_cons hhlt, ← hu]; exact List.mem_cons_self
    have hmemcov : ∀ a ∈ qc.take h ++ [u], a ∈ cov := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact (P.mem.q_set a).1 (List.mem_of_mem_take ha)
      · rw [List.mem_singleton] at ha
        rw [ha]; exact huc
    refine ⟨(∑ v ∈ T \ (qc'.take (h + 1)).toFinset, pw n adj v) + mc n * pot T cov' up',
      ⟨((fc.trans c1).trans fs).trans f2, fun v hv => by
          rw [update_of_ne (by omega), est v hv, e1 _ (by omega) (by omega)]
          exact fstamp v hv, h + 1, cov', up', rep',
        sz', top', qc', update_self .., by omega,
        ⟨P'.uf, P'.mem.frame g.sub P'.uf.sub hqlen' hH (by rw [update_of_ne (by omega)])
          (fun a h1 _ _ => by rw [update_of_ne (by omega)]), P'.reach⟩, ?_, le_rfl⟩, ?_⟩
    · rw [htake]
      intro a ha w haw hw
      have hac := hmemcov a ha
      have hwc := hmemcov w hw
      rcases List.mem_append.1 ha with ha' | ha'
      · rcases List.mem_append.1 hw with hw' | hw'
        · exact hco a hac w hwc (hdone a ha' w haw hw')
        · rw [List.mem_singleton] at hw'
          rw [hw'] at haw ⊢
          have hau : a ∈ adj u := M.adj_symm a (P.uf.sub hac) u huT haw
          exact (hall a hau hac).symm
      · rw [List.mem_singleton] at ha'
        rw [ha'] at haw ⊢
        exact hall w haw hwc
    · have e : T \ (qc.take h).toFinset = insert u (T \ (qc'.take (h + 1)).toFinset) := by
        rw [htake]
        ext w
        simp only [Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset, List.mem_append,
          List.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hw : w = u
          · exact Or.inl hw
          · exact Or.inr ⟨h1, fun h => h.elim h2 hw⟩
        · rintro (hw | ⟨h1, h2⟩)
          · rw [hw]; exact ⟨huT, hunot⟩
          · exact ⟨h1, fun h => h2 (Or.inl h)⟩
      have hnot : u ∉ T \ (qc'.take (h + 1)).toFinset := by
        rw [htake]; simp
      rw [e, Finset.sum_insert hnot] at hp
      unfold pw at hp ⊢
      omega
  · rintro t p τ ⟨fc, fstamp, h, cov, up, rep, sz, top, qc, h71, hh, P, hdone, hp⟩ hnlt ht
    have t41 : τ 41 = (qc.length : ℤ) := P.mem.tail
    have hhe : h = qc.length := by
      rw [h71, t41] at hnlt
      have : ¬ h < qc.length := by exact_mod_cast hnlt
      omega
    refine ⟨?_, fc, cov, up, rep, sz, top, qc, P, P.reach, ?_⟩
    · have h1 := Nat.mul_le_mul_left (mc n) (pot_le T cov0 up0 P0.uf.sub)
      have e : mc n * (2 * T.card) = 2 * T.card * mc n := Nat.mul_comm _ _
      omega
    · intro x y R1 R2 h1 h2 hx hy hadj
      obtain ⟨hxc, ex⟩ := fam_cls h1 hx
      obtain ⟨hyc, ey⟩ := fam_cls h2 hy
      have hq : ∀ v ∈ cov, v ∈ qc.take h := by
        intro v hv
        rw [hhe, List.take_length]
        exact (P.mem.q_set v).2 hv
      have := hdone x (hq x hxc) y hadj (hq y hyc)
      rw [← ex, ← ey]
      exact cls_congr this

/-! ## Member lists -/

/-- A list of nodes linked through the array at `base`; `v` is encoded by `v + 1`. -/
def NList (σ : Regs) (base : ℕ) : ℤ → List ℕ → Prop
  | h, [] => h = 0
  | h, v :: t => h = ((v + 1 : ℕ) : ℤ) ∧ NList σ base (σ (base + v)) t

theorem NList.congr {σ σ' : Regs} {base : ℕ} {h : ℤ} {l : List ℕ}
    (e : ∀ v ∈ l, σ' (base + v) = σ (base + v)) (hl : NList σ base h l) : NList σ' base h l := by
  induction l generalizing h with
  | nil => exact hl
  | cons v t ih =>
    refine ⟨hl.1, ?_⟩
    rw [e v (by simp)]
    exact ih (fun w hw => e w (List.mem_cons_of_mem _ hw)) hl.2

end
end MinDegST.Reg
end

section
/-! The output of the regions of one molecule, and the specification of the whole procedure. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem Seg.congr {σ σ' : Regs} {a : ℕ} {l : List ℕ} (h : Seg σ a l)
    (e : ∀ b, a ≤ b → b < a + l.length → σ' b = σ b) : Seg σ' a l := fun i hi => by
  rw [e _ (by omega) (by omega)]; exact h i hi

theorem Seg.append {σ : Regs} {a : ℕ} {l m : List ℕ} (h : Seg σ a l) (h' : Seg σ (a + l.length) m) :
    Seg σ a (l ++ m) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hil : i < l.length
  · rw [List.getElem_append_left hil]; exact h i hil
  · rw [List.getElem_append_right (by omega), ← h' (i - l.length) (by omega)]
    congr 1; omega

theorem Seg.snoc {σ : Regs} {a x : ℕ} {l : List ℕ} (h : Seg σ a l) (hx : σ (a + l.length) = (x : ℤ)) :
    Seg σ a (l ++ [x]) := by
  refine h.append (fun i hi => ?_)
  have : i = 0 := by simpa using hi
  subst this
  simpa using hx

theorem enc_append (L M : List (List ℕ)) : enc (L ++ M) = enc L ++ enc M := by
  simp [enc]

theorem enc_length (L : List (List ℕ)) : (enc L).length = (L.map fun S => S.length + 1).sum := by
  simp only [enc, List.length_flatMap, List.length_cons]

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## Member lists -/

theorem members_spec (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ) {ql : List ℕ} (Q : QMem n H0 j pr dep T ql σ)
    (hql : ql.toFinset = T) {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ}
    (u : UF T pr cov up rep sz top) (m : UMem n H0 T pr dep σ cov up sz top qc)
    (hm0 : ∀ v ∈ T, σ (H0 + 11 * n + v) = 0) :
    Runs V members σ (fun t σ' => t ≤ T.card * (fc n + 25) + 5 ∧ (∀ wp, CFrame n H0 T wp σ σ') ∧
      σ' 31 = σ 31 ∧ (∀ a, H0 + 3 * n ≤ a → a < H0 + 11 * n → σ' a = σ a) ∧
      (∀ a, a < 42 → σ' a = σ a) ∧
      ∀ d ∈ cov, rep d = d → ∃ l : List ℕ, NList σ' (H0 + 12 * n) (σ' (H0 + 11 * n + d)) l ∧
        l.Nodup ∧ l.toFinset = cls cov rep d) := by
  have g := M.inst
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hlo := M.lo_le
  have hlen : ql.length = T.card := by rw [← hql, List.toFinset_card_of_nodup Q.nodup]
  have hmemT : ∀ v, v ∈ ql ↔ v ∈ T := fun v => by rw [← hql, List.mem_toFinset]
  unfold members
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = update σ 71 0 := ⟨_, rfl⟩
  rw [← hσ1]
  have k1 : ∀ a, a ≠ 71 → σ1 a = σ a := fun a ha => by rw [hσ1, update_of_ne ha]
  -- what the loop leaves alone
  let Keep : Regs → Prop := fun τ => (∀ a, a < 42 ∨ (48 ≤ a ∧ a < 71) ∨ 79 ≤ a →
    (∀ v ∈ T, a ≠ H0 + 11 * n + v ∧ a ≠ H0 + 12 * n + v) → τ a = σ a)
  have KeepF : ∀ τ, Keep τ → (∀ wp, CFrame n H0 T wp σ τ) ∧ τ 31 = σ 31 ∧
      (∀ a, H0 + 3 * n ≤ a → a < H0 + 11 * n → τ a = σ a) ∧ (∀ a, a < 42 → τ a = σ a) := by
    intro τ h
    refine ⟨fun wp a h1 h2 _ _ => h a (by omega) (fun v hv => ?_), h 31 (by omega) (fun v _ => by omega),
      fun a h1 h2 => h a (by omega) (fun v hv => by have := g.sub v hv; omega),
      fun a ha => h a (by omega) (fun v _ => by omega)⟩
    have := h2 v hv
    exact ⟨this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2⟩
  refine r_whileP (fun p τ => Keep τ ∧ ∃ i : ℕ, i ≤ ql.length ∧ τ 71 = (i : ℤ) ∧
      (∀ d ∈ cov, rep d = d → ∃ l : List ℕ, NList τ (H0 + 12 * n) (τ (H0 + 11 * n + d)) l ∧
        l.Nodup ∧ ∀ w, w ∈ l ↔ w ∈ ql.take i ∧ w ∈ cov ∧ rep w = d) ∧
      (fc n + 20) * (ql.length - i) ≤ p)
    ((fc n + 20) * ql.length) ?_ ?_ ?_
  · refine ⟨fun a h _ => k1 a (by omega), 0, by omega, by rw [hσ1, update_self]; simp,
      fun d hd _ => ⟨[], ?_, List.nodup_nil, by simp⟩, by simp⟩
    have hdT := u.sub hd
    have := g.sub d hdT
    show σ1 (H0 + 11 * n + d) = 0
    rw [k1 _ (by omega)]; exact hm0 d hdT
  · rintro p τ ⟨kp, i, hi', h71, hlists, hp⟩ hlt
    obtain ⟨_, e31, emem, ereg⟩ := KeepF τ kp
    have t31 : τ 31 = (ql.length : ℤ) := by rw [e31]; exact Q.cnt
    have hilt : i < ql.length := by
      rw [h71, t31] at hlt; exact_mod_cast hlt
    obtain ⟨v, hv⟩ : ∃ v, v = ql[i]'hilt := ⟨_, rfl⟩
    have hvq : v ∈ ql := hv ▸ List.getElem_mem hilt
    have hvT := (hmemT v).1 hvq
    have hvn := g.sub v hvT
    have t14 : τ 14 = ((H0 + 9 * n : ℕ) : ℤ) := by rw [ereg 14 (by omega)]; exact S.cn.r14
    have t11 : τ 11 = ((H0 + 6 * n : ℕ) : ℤ) := by rw [ereg 11 (by omega)]; exact S.cn.r11
    have t3 : τ 3 = ((1 : ℕ) : ℤ) := by rw [ereg 3 (by omega)]; exact S.cn.r3
    have t19 : τ 19 = 0 := by rw [ereg 19 (by omega)]; exact S.cn.r19
    have eq : τ (H0 + 9 * n + i) = (v : ℤ) := by
      rw [emem _ (by omega) (by omega), Q.q i hilt, hv]
    have eup : τ (H0 + 6 * n + v) = if v ∈ cov then ((up v + 1 : ℕ) : ℤ) else 0 := by
      rw [emem _ (by omega) (by omega)]; exact m.up_mem v hvT
    have hvtake : v ∉ ql.take i := by
      have h := Q.nodup
      rw [← List.take_append_drop i ql, List.nodup_append] at h
      intro hm
      refine h.2.2 v hm v ?_ rfl
      rw [List.drop_eq_getElem_cons hilt, ← hv]; exact List.mem_cons_self
    have htake : ql.take (i + 1) = ql.take i ++ [v] := by
      rw [List.take_succ_eq_append_getElem hilt, ← hv]
    unfold memBody
    refine r_seq (r_addN (H0 + 9 * n) i t14 h71 (by omega) ?_)
    refine r_seq (r_loadN (H0 + 9 * n + i) (v : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, eq]) ?_)
    refine r_seq (r_addN (H0 + 6 * n) v (by simp (disch := omega) only [update_of_ne, t11])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + 6 * n + v) (if v ∈ cov then ((up v + 1 : ℕ) : ℤ) else 0)
      (update_self ..) (by simp (disch := omega) only [update_of_ne, eup]) ?_)
    obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update (update (update (update τ 72 ((H0 + 9 * n + i : ℕ) : ℤ))
        72 (v : ℤ)) 75 ((H0 + 6 * n + v : ℕ) : ℤ)) 76
        (if v ∈ cov then ((up v + 1 : ℕ) : ℤ) else 0) := ⟨_, rfl⟩
    rw [← hτ1]
    have e1 : ∀ a, a ≠ 72 → a ≠ 75 → a ≠ 76 → τ1 a = τ a := by
      intro a h1 h2 h3
      rw [hτ1]
      simp only [update_of_ne h1, update_of_ne h2, update_of_ne h3]
    have kp1 : Keep τ1 := fun a h1 h2 => by
      rw [e1 a (by omega) (by omega) (by omega)]; exact kp a h1 h2
    have q76 : τ1 76 = if v ∈ cov then ((up v + 1 : ℕ) : ℤ) else 0 := by rw [hτ1, update_self]
    have q72 : τ1 72 = (v : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q19 : τ1 19 = 0 := by rw [e1 19 (by omega) (by omega) (by omega)]; exact t19
    have hif : Runs V (.ifle 76 19 .skip memAdd) τ1 (fun t σ' => t ≤ fc n + 10 ∧ Keep σ' ∧
        σ' 71 = τ1 71 ∧ σ' 3 = τ1 3 ∧
        ∀ d ∈ cov, rep d = d → ∃ l : List ℕ, NList σ' (H0 + 12 * n) (σ' (H0 + 11 * n + d)) l ∧
          l.Nodup ∧ ∀ w, w ∈ l ↔ w ∈ ql.take (i + 1) ∧ w ∈ cov ∧ rep w = d) := by
      refine r_ifle (fun hle => ?_) (fun hle => ?_)
      · have hvc : v ∉ cov := by
          intro h
          rw [q76, q19, if_pos h] at hle
          omega
        refine r_skip ⟨by omega, kp1, rfl, rfl, fun d hd hdr => ?_⟩
        obtain ⟨l, hl, hnd, hmem⟩ := hlists d hd hdr
        have := g.sub d (u.sub hd)
        refine ⟨l, ?_, hnd, fun w => ?_⟩
        · rw [e1 (H0 + 11 * n + d) (by omega) (by omega) (by omega)]
          refine hl.congr (fun w hw => ?_)
          have := g.sub w (u.sub ((hmem w).1 hw).2.1)
          exact e1 _ (by omega) (by omega) (by omega)
        · rw [hmem, htake, List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
          · rintro ⟨h1 | h1, h2⟩
            · exact ⟨h1, h2⟩
            · exact absurd (h1 ▸ h2.1) hvc
      · have hvc : v ∈ cov := by
          by_contra h
          rw [q76, q19, if_neg h] at hle
          exact hle le_rfl
        unfold memAdd
        refine r_seq (r_copy ?_)
        rw [q72]
        obtain ⟨τ2, hτ2⟩ : ∃ τ2, τ2 = update τ1 42 (v : ℤ) := ⟨_, rfl⟩
        rw [← hτ2]
        have e2 : ∀ a, a ≠ 42 → τ2 a = τ1 a := fun a ha => by rw [hτ2, update_of_ne ha]
        have c2 : Const n H0 k τ2 := S.cn.frame (fun a ha => by
          rw [e2 a (by omega), e1 a (by omega) (by omega) (by omega), ereg a (by omega)])
        have m2 : UMem n H0 T pr dep τ2 cov up sz top qc :=
          m.frame g.sub u.sub (le_trans (m.len_le u.sub) hTn) hH
            (by rw [e2 41 (by omega), e1 41 (by omega) (by omega) (by omega), ereg 41 (by omega)])
            (fun a h1 h2 _ => by
              rw [e2 a (by omega), e1 a (by omega) (by omega) (by omega),
                emem a (by omega) (by omega)])
        refine r_seq (r_mono (find_spec g c2 u m2 hvc (by rw [hτ2, update_self])) ?_)
        rintro tf τ3 ⟨ht3, h42, e3⟩
        set d := rep v with hd
        have hdc : d ∈ cov := u.rep_cov v hvc
        have hdr : rep d = d := u.rep_rep hvc
        have hdn := g.sub d (u.sub hdc)
        have e3' : ∀ a, a < 42 ∨ 48 ≤ a → τ3 a = τ1 a := fun a ha => by
          rw [e3 a ha, e2 a (by omega)]
        have r16 : τ3 16 = ((H0 + 11 * n : ℕ) : ℤ) := by
          rw [e3' 16 (by omega), e1 16 (by omega) (by omega) (by omega), ereg 16 (by omega)]
          exact S.cn.r16
        have r17 : τ3 17 = ((H0 + 12 * n : ℕ) : ℤ) := by
          rw [e3' 17 (by omega), e1 17 (by omega) (by omega) (by omega), ereg 17 (by omega)]
          exact S.cn.r17
        have r72 : τ3 72 = (v : ℤ) := by rw [e3' 72 (by omega)]; exact q72
        have r3 : τ3 3 = ((1 : ℕ) : ℤ) := by
          rw [e3' 3 (by omega), e1 3 (by omega) (by omega) (by omega)]; exact t3
        have emhd : τ3 (H0 + 11 * n + d) = τ (H0 + 11 * n + d) := by
          rw [e3' _ (by omega), e1 _ (by omega) (by omega) (by omega)]
        refine r_seq (r_addN (H0 + 11 * n) d r16 h42 (by omega) ?_)
        refine r_seq (r_loadN (H0 + 11 * n + d) (τ (H0 + 11 * n + d)) (update_self ..)
          (by simp (disch := omega) only [update_of_ne, emhd]) ?_)
        refine r_seq (r_addN (H0 + 12 * n) v (by simp (disch := omega) only [update_of_ne, r17])
          (by simp (disch := omega) only [update_of_ne, r72]) (by omega) ?_)
        refine r_seq (r_storeN (H0 + 12 * n + v) (τ (H0 + 11 * n + d))
          (by simp (disch := omega) only [update_self])
          (by simp (disch := omega) only [update_of_ne, update_self]) ?_)
        refine r_seq (r_addN v 1 (by simp (disch := omega) only [update_of_ne, r72])
          (by simp (disch := omega) only [update_of_ne, r3]) (by omega) ?_)
        refine r_storeN (H0 + 11 * n + d) ((v + 1 : ℕ) : ℤ)
          (by simp (disch := omega) only [update_of_ne, update_self])
          (by simp (disch := omega) only [update_self]) ?_
        refine ⟨by omega, ?_, ?_, ?_, ?_⟩
        · intro a h1 h2
          have h2d := h2 d (u.sub hdc)
          have h2v := h2 v hvT
          simp (disch := omega) only [update_of_ne]
          rw [e3' a (by omega), e1 a (by omega) (by omega) (by omega)]
          exact kp a h1 h2
        · simp (disch := omega) only [update_of_ne]
          rw [e3' 71 (by omega)]
        · simp (disch := omega) only [update_of_ne]
          rw [e3' 3 (by omega)]
        · intro d' hd' hdr'
          obtain ⟨l, hl, hnd, hmem⟩ := hlists d' hd' hdr'
          have hd'n := g.sub d' (u.sub hd')
          have hlv : ∀ w ∈ l, w ≠ v ∧ w < n := by
            intro w hw
            have h := (hmem w).1 hw
            exact ⟨fun e => hvtake (e ▸ h.1), g.sub w (u.sub h.2.1)⟩
          have hcong : ∀ (τ' : Regs), (∀ w, w ≠ v → w < n →
                τ' (H0 + 12 * n + w) = τ (H0 + 12 * n + w)) → ∀ x : ℤ,
              x = τ (H0 + 11 * n + d') → NList τ' (H0 + 12 * n) x l := by
            intro τ' h x hx
            rw [hx]
            exact hl.congr (fun w hw => h w (hlv w hw).1 (hlv w hw).2)
          have hrest : ∀ w, w ≠ v → w < n → ∀ a, a = H0 + 12 * n + w →
              τ3 a = τ (H0 + 12 * n + w) := by
            intro w _ _ a ha
            rw [ha, e3' _ (by omega), e1 _ (by omega) (by omega) (by omega)]
          by_cases hdd : d' = d
          · refine ⟨v :: l, ⟨?_, ?_⟩, List.nodup_cons.2 ⟨fun h => (hlv v h).1 rfl, hnd⟩, fun w => ?_⟩
            · rw [hdd, update_self]
            · refine hcong _ (fun w h1 h2 => ?_) _ ?_
              · simp (disch := omega) only [update_of_ne]
                exact hrest w h1 h2 _ rfl
              · simp (disch := omega) only [update_of_ne, update_self]
                rw [hdd]
            · rw [List.mem_cons, hmem, htake, List.mem_append, List.mem_singleton]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact ⟨Or.inr h, h ▸ hvc, by rw [h, hdd]⟩
                · exact ⟨Or.inl h1, h2⟩
              · rintro ⟨h1 | h1, h2⟩
                · exact Or.inr ⟨h1, h2⟩
                · exact Or.inl h1
          · refine ⟨l, ?_, hnd, fun w => ?_⟩
            · refine hcong _ (fun w h1 h2 => ?_) _ ?_
              · simp (disch := omega) only [update_of_ne]
                exact hrest w h1 h2 _ rfl
              · simp (disch := omega) only [update_of_ne]
                rw [e3' _ (by omega), e1 _ (by omega) (by omega) (by omega)]
            · rw [hmem, htake, List.mem_append, List.mem_singleton]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
              · rintro ⟨h1 | h1, h2⟩
                · exact ⟨h1, h2⟩
                · exact absurd (h2.2.symm.trans (h1 ▸ hd.symm)) hdd
    refine r_seq (r_mono hif ?_)
    rintro t σ' ⟨ht, kp', e71', e3', hl'⟩
    have s71 : σ' 71 = (i : ℤ) := by
      rw [e71', e1 71 (by omega) (by omega) (by omega)]; exact h71
    have s3 : σ' 3 = ((1 : ℕ) : ℤ) := by
      rw [e3', e1 3 (by omega) (by omega) (by omega)]; exact t3
    refine r_addN i 1 s71 s3 (by omega) ?_
    refine ⟨(fc n + 20) * (ql.length - (i + 1)), ⟨?_, i + 1, by omega, update_self .., ?_, le_rfl⟩,
      ?_⟩
    · intro a h1 h2
      rw [update_of_ne (by omega)]
      exact kp' a h1 h2
    · intro d hd hdr
      obtain ⟨l, hl, hnd, hmem⟩ := hl' d hd hdr
      have := g.sub d (u.sub hd)
      refine ⟨l, ?_, hnd, hmem⟩
      rw [update_of_ne (by omega)]
      refine hl.congr (fun w hw => ?_)
      rw [update_of_ne (by omega)]
    · have : ql.length - i = (ql.length - (i + 1)) + 1 := by omega
      rw [this, Nat.mul_add, Nat.mul_one] at hp
      omega
  · rintro t p τ ⟨kp, i, hi', h71, hlists, hp⟩ hnlt ht
    obtain ⟨cf, e31, emem, ereg⟩ := KeepF τ kp
    have t31 : τ 31 = (ql.length : ℤ) := by rw [e31]; exact Q.cnt
    have hie : i = ql.length := by
      rw [h71, t31] at hnlt
      have : ¬ i < ql.length := by exact_mod_cast hnlt
      omega
    refine ⟨?_, cf, e31, emem, ereg, fun d hd hdr => ?_⟩
    · have h1 : (fc n + 20) * ql.length + 1 ≤ T.card * (fc n + 25) + 1 := by
        rw [hlen, Nat.mul_comm]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
      omega
    · obtain ⟨l, hl, hnd, hmem⟩ := hlists d hd hdr
      refine ⟨l, hl, hnd, ?_⟩
      ext w
      rw [List.mem_toFinset, hmem, mem_cls, hie, List.take_length, hmemT, hdr]
      exact ⟨fun h => h.2, fun h => ⟨u.sub h.1, h⟩⟩

/-! ## Output -/

/-- `v` is the representative of its class. -/
def isRoot (cov : Finset ℕ) (up : ℕ → ℕ) (v : ℕ) : Bool := decide (v ∈ cov ∧ up v = v)

/-- The output cells of distinct classes number at most `2·|T|`. -/
theorem enc_bound {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} (u : UF T pr cov up rep sz top)
    (memb : ℕ → List ℕ) (hm : ∀ d ∈ cov, rep d = d → (memb d).Nodup ∧ (memb d).toFinset = cls cov rep d)
    (R : List ℕ) (hR : R.Nodup) (hr : ∀ d ∈ R, d ∈ cov ∧ rep d = d) :
    (enc (R.map memb)).length ≤ 2 * T.card := by
  rw [enc_length, List.map_map]
  have e : (R.map ((fun S => S.length + 1) ∘ memb)).sum
      = ∑ d ∈ R.toFinset, ((cls cov rep d).card + 1) := by
    rw [List.sum_toFinset _ hR]
    congr 1
    refine List.map_congr_left (fun d hd => ?_)
    obtain ⟨h1, h2⟩ := hm d (hr d hd).1 (hr d hd).2
    rw [Function.comp, ← h2, List.toFinset_card_of_nodup h1]
  rw [e, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one]
  have h1 : ∑ d ∈ R.toFinset, (cls cov rep d).card ≤ cov.card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card (fun w hw => ?_)
      obtain ⟨d, _, hw⟩ := Finset.mem_biUnion.1 hw
      exact (mem_cls.1 hw).1
    · intro a ha b hb hab
      rw [Function.onFun, Finset.disjoint_left]
      intro w h1 h2
      rw [mem_cls] at h1 h2
      have ha' := hr a (List.mem_toFinset.1 ha)
      have hb' := hr b (List.mem_toFinset.1 hb)
      rw [ha'.2] at h1
      rw [hb'.2] at h2
      exact hab (h1.2.symm.trans h2.2)
  have h2 : R.toFinset.card ≤ cov.card :=
    Finset.card_le_card (fun d hd => (hr d (List.mem_toFinset.1 hd)).1)
  have h3 := Finset.card_le_card u.sub
  omega

/-- Copy one member list to the output. -/
theorem outMem_spec (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {wp : ℕ} {σ : Regs}
    (l : List ℕ) (hl : ∀ w ∈ l, w < n) (done : List ℕ) (h3 : σ 3 = ((1 : ℕ) : ℤ))
    (h19 : σ 19 = 0) (h17 : σ 17 = ((H0 + 12 * n : ℕ) : ℤ))
    (h22 : σ 22 = ((wp + done.length : ℕ) : ℤ)) (hseg : Seg σ wp done)
    (h73 : NList σ (H0 + 12 * n) (σ 73) l) (hwp : H0 + 13 * n ≤ wp)
    (hroom : wp + done.length + l.length ≤ H0 + 15 * n + 8) :
    Runs V (.whilelt 19 73 outMem) σ (fun t σ' => t ≤ 8 * l.length + 1 ∧
      Seg σ' wp (done ++ l) ∧ σ' 22 = ((wp + (done ++ l).length : ℕ) : ℤ) ∧
      (∀ a, a ≠ 22 → a ≠ 73 → a ≠ 74 → a ≠ 75 →
        (a < wp + done.length ∨ wp + done.length + l.length ≤ a) → σ' a = σ a)) := by
  have g := M.inst
  have hH := g.base
  have hV := g.bound
  refine r_whileP (fun p τ => (∀ a, a ≠ 22 → a ≠ 73 → a ≠ 74 → a ≠ 75 →
        (a < wp + done.length ∨ wp + done.length + l.length ≤ a) → τ a = σ a) ∧
      ∃ pre todo, l = pre ++ todo ∧ NList τ (H0 + 12 * n) (τ 73) todo ∧
        Seg τ wp (done ++ pre) ∧ τ 22 = ((wp + (done ++ pre).length : ℕ) : ℤ) ∧
        8 * todo.length ≤ p)
    (8 * l.length) ?_ ?_ ?_
  · exact ⟨fun _ _ _ _ _ _ => rfl, [], l, rfl, h73, by simpa using hseg, by simpa using h22, le_rfl⟩
  · rintro p τ ⟨kp, pre, todo, hsplit, hn, hs, h22', hp⟩ hlt
    have t19 : τ 19 = 0 := by
      rw [kp 19 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h19
    cases todo with
    | nil =>
      simp only [NList] at hn
      rw [t19, hn] at hlt
      exact absurd hlt (lt_irrefl _)
    | cons w rest =>
      obtain ⟨e73, hrest⟩ := hn
      have hwn : w < n := hl w (by rw [hsplit]; simp)
      have hlen : (done ++ pre).length + rest.length + 1 = done.length + l.length := by
        rw [hsplit]
        simp only [List.length_append, List.length_cons]
        omega
      have hlen2 : done.length ≤ (done ++ pre).length := by
        rw [List.length_append]; omega
      have t3 : τ 3 = ((1 : ℕ) : ℤ) := by
        rw [kp 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3
      have t17 : τ 17 = ((H0 + 12 * n : ℕ) : ℤ) := by
        rw [kp 17 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h17
      unfold outMem
      refine r_seq (r_subN (w + 1) 1 e73 t3 (by omega) (by omega) ?_)
      rw [show w + 1 - 1 = w by omega]
      obtain ⟨x, hx⟩ : ∃ x, x = wp + (done ++ pre).length := ⟨_, rfl⟩
      rw [← hx] at h22'
      refine r_seq (r_storeN x (w : ℤ) (by simp (disch := omega) only [update_of_ne, h22'])
        (update_self ..) ?_)
      refine r_seq (r_addN x 1 (by simp (disch := omega) only [update_of_ne, h22'])
        (by simp (disch := omega) only [update_of_ne, t3]) (by omega) ?_)
      refine r_seq (r_addN (H0 + 12 * n) w (by simp (disch := omega) only [update_of_ne, t17])
        (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
      have enext : ∀ v, v < n → τ (H0 + 12 * n + v) = τ (H0 + 12 * n + v) := fun _ _ => rfl
      refine r_loadN (H0 + 12 * n + w) (τ (H0 + 12 * n + w)) (update_self ..)
        (by simp (disch := omega) only [update_of_ne]) ?_
      obtain ⟨τ', hτ'⟩ : ∃ τ', τ' = update (update (update (update (update τ 74 (w : ℤ)) x (w : ℤ))
          22 ((x + 1 : ℕ) : ℤ)) 75 ((H0 + 12 * n + w : ℕ) : ℤ)) 73 (τ (H0 + 12 * n + w)) := ⟨_, rfl⟩
      rw [← hτ']
      have e' : ∀ a, a ≠ 22 → a ≠ 73 → a ≠ 74 → a ≠ 75 → a ≠ x → τ' a = τ a := by
        intro a h1 h2 h3' h4 h5
        rw [hτ']
        simp only [update_of_ne h1, update_of_ne h2, update_of_ne h3', update_of_ne h4,
          update_of_ne h5]
      have hxv : τ' x = (w : ℤ) := by
        rw [hτ']
        simp (disch := omega) only [update_of_ne, update_self]
      have hlist : (done ++ (pre ++ [w])).length = (done ++ pre).length + 1 := by
        simp only [List.length_append, List.length_singleton]
        omega
      refine ⟨8 * rest.length, ⟨?_, pre ++ [w], rest, by rw [hsplit]; simp, ?_, ?_, ?_, le_rfl⟩, ?_⟩
      · intro a h1 h2 h3' h4 h5
        rw [e' a h1 h2 h3' h4 (by omega)]
        exact kp a h1 h2 h3' h4 h5
      · have e : τ' 73 = τ (H0 + 12 * n + w) := by rw [hτ', update_self]
        rw [e]
        refine hrest.congr (fun v hv => ?_)
        have := hl v (by rw [hsplit]; simp [hv])
        exact e' _ (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [← List.append_assoc]
        refine (hs.congr (fun b h1 h2 => ?_)).snoc ?_
        · exact e' b (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [← hx]; exact hxv
      · rw [hlist, ← Nat.add_assoc, ← hx, hτ']
        simp (disch := omega) only [update_of_ne, update_self]
      · rw [List.length_cons] at hp
        omega
  · rintro t p τ ⟨kp, pre, todo, hsplit, hn, hs, h22', hp⟩ hnlt ht
    have t19 : τ 19 = 0 := by
      rw [kp 19 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h19
    cases todo with
    | nil =>
      rw [List.append_nil] at hsplit
      rw [← hsplit] at hs h22'
      exact ⟨by omega, hs, h22', kp⟩
    | cons w rest =>
      rw [t19, hn.1] at hnlt
      exact absurd (show (0 : ℤ) < ((w + 1 : ℕ) : ℤ) by omega) hnlt

set_option maxHeartbeats 4000000 in
theorem emit_spec (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ) {ql : List ℕ} (Q : QMem n H0 j pr dep T ql σ)
    (hql : ql.toFinset = T) {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ}
    (u : UF T pr cov up rep sz top) (m : UMem n H0 T pr dep σ cov up sz top qc)
    (memb : ℕ → List ℕ) (hm : ∀ d ∈ cov, rep d = d → (memb d).Nodup ∧ (memb d).toFinset = cls cov rep d)
    (hmem : ∀ d ∈ cov, rep d = d → NList σ (H0 + 12 * n) (σ (H0 + 11 * n + d)) (memb d))
    {wp c0 : ℕ} (h22 : σ 22 = (wp : ℤ)) (h23 : σ 23 = (c0 : ℤ)) (hwp : H0 + 13 * n ≤ wp)
    (hroom : wp + 2 * T.card ≤ H0 + 15 * n + 8) (hc0 : c0 ≤ 2 * n) :
    Runs V emit σ (fun t σ' => t ≤ 70 * T.card + 5 ∧ CFrame n H0 T wp σ σ' ∧
      (∀ a, H0 ≤ a → a < H0 + 13 * n → σ' a = σ a) ∧
      Seg σ' wp (enc ((ql.filter (isRoot cov up)).map memb)) ∧
      σ' 22 = ((wp + (enc ((ql.filter (isRoot cov up)).map memb)).length : ℕ) : ℤ) ∧
      σ' 23 = ((c0 + (ql.filter (isRoot cov up)).length : ℕ) : ℤ)) := by
  have g := M.inst
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hlo := M.lo_le
  have hlen : ql.length = T.card := by rw [← hql, List.toFinset_card_of_nodup Q.nodup]
  have hmemT : ∀ v, v ∈ ql ↔ v ∈ T := fun v => by rw [← hql, List.mem_toFinset]
  have hroot : ∀ d, isRoot cov up d = true → d ∈ cov ∧ up d = d := fun d h => of_decide_eq_true h
  have hbound : ∀ l : List ℕ, l.Sublist ql →
      (enc ((l.filter (isRoot cov up)).map memb)).length ≤ 2 * T.card := by
    intro l hl
    refine enc_bound u memb hm _ ((Q.nodup.sublist hl).filter _) (fun d hd => ?_)
    have := hroot d (List.mem_filter.1 hd).2
    exact ⟨this.1, u.root d this.1 this.2⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℕ, Φ = fun i => 30 * (ql.length - i) +
      20 * (enc (((ql.drop i).filter (isRoot cov up)).map memb)).length := ⟨_, rfl⟩
  unfold emit
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = update σ 71 0 := ⟨_, rfl⟩
  rw [← hσ1]
  have k1 : ∀ a, a ≠ 71 → σ1 a = σ a := fun a ha => by rw [hσ1, update_of_ne ha]
  have f1 : CFrame n H0 T wp σ σ1 := fun a h1 _ _ _ => k1 a (by omega)
  refine r_whileP (fun p τ => CFrame n H0 T wp σ τ ∧
      (∀ a, a < 22 ∨ (24 ≤ a ∧ a < 71) ∨ (H0 ≤ a ∧ a < H0 + 13 * n) → τ a = σ a) ∧
      ∃ i : ℕ, i ≤ ql.length ∧ τ 71 = (i : ℤ) ∧
        Seg τ wp (enc (((ql.take i).filter (isRoot cov up)).map memb)) ∧
        τ 22 = ((wp + (enc (((ql.take i).filter (isRoot cov up)).map memb)).length : ℕ) : ℤ) ∧
        τ 23 = ((c0 + ((ql.take i).filter (isRoot cov up)).length : ℕ) : ℤ) ∧ Φ i ≤ p)
    (Φ 0) ?_ ?_ ?_
  · refine ⟨f1, fun a h => k1 a (by omega), 0, by omega, by rw [hσ1, update_self]; simp,
      by intro i hi; simp [enc] at hi, ?_, ?_, le_rfl⟩
    · rw [k1 22 (by omega), h22]; simp [enc]
    · rw [k1 23 (by omega), h23]; simp
  · rintro p τ ⟨fc, kp, i, hi', h71, hseg, t22, t23, hp⟩ hlt
    have t31 : τ 31 = (ql.length : ℤ) := by rw [kp 31 (by omega)]; exact Q.cnt
    have hilt : i < ql.length := by
      rw [h71, t31] at hlt; exact_mod_cast hlt
    obtain ⟨v, hv⟩ : ∃ v, v = ql[i]'hilt := ⟨_, rfl⟩
    have hvq : v ∈ ql := hv ▸ List.getElem_mem hilt
    have hvT := (hmemT v).1 hvq
    have hvn := g.sub v hvT
    have t14 : τ 14 = ((H0 + 9 * n : ℕ) : ℤ) := by rw [kp 14 (by omega)]; exact S.cn.r14
    have t11 : τ 11 = ((H0 + 6 * n : ℕ) : ℤ) := by rw [kp 11 (by omega)]; exact S.cn.r11
    have t12 : τ 12 = ((H0 + 7 * n : ℕ) : ℤ) := by rw [kp 12 (by omega)]; exact S.cn.r12
    have t16 : τ 16 = ((H0 + 11 * n : ℕ) : ℤ) := by rw [kp 16 (by omega)]; exact S.cn.r16
    have t17 : τ 17 = ((H0 + 12 * n : ℕ) : ℤ) := by rw [kp 17 (by omega)]; exact S.cn.r17
    have t3 : τ 3 = ((1 : ℕ) : ℤ) := by rw [kp 3 (by omega)]; exact S.cn.r3
    have t19 : τ 19 = 0 := by rw [kp 19 (by omega)]; exact S.cn.r19
    have eq : τ (H0 + 9 * n + i) = (v : ℤ) := by rw [kp _ (by omega), Q.q i hilt, hv]
    have eup : τ (H0 + 6 * n + v) = if v ∈ cov then ((up v + 1 : ℕ) : ℤ) else 0 := by
      rw [kp _ (by omega)]; exact m.up_mem v hvT
    have htake : ql.take (i + 1) = ql.take i ++ [v] := by
      rw [List.take_succ_eq_append_getElem hilt, ← hv]
    have hdrop : ql.drop i = v :: ql.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hilt, ← hv]
    have hupn : v ∈ cov → up v < n := fun h => g.sub _ (u.sub (u.up_cov v h))
    unfold emitBody
    refine r_seq (r_addN (H0 + 9 * n) i t14 h71 (by omega) ?_)
    refine r_seq (r_loadN (H0 + 9 * n + i) (v : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, eq]) ?_)
    refine r_seq (r_addN (H0 + 6 * n) v (by simp (disch := omega) only [update_of_ne, t11])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + 6 * n + v) (if v ∈ cov then ((up v + 1 : ℕ) : ℤ) else 0)
      (update_self ..) (by simp (disch := omega) only [update_of_ne, eup]) ?_)
    refine r_seq (r_addN v 1 (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, t3]) (by omega) ?_)
    obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update (update (update (update (update τ 72
        ((H0 + 9 * n + i : ℕ) : ℤ)) 72 (v : ℤ)) 75 ((H0 + 6 * n + v : ℕ) : ℤ)) 76
        (if v ∈ cov then ((up v + 1 : ℕ) : ℤ) else 0)) 77 ((v + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hτ1]
    have e1 : ∀ a, a ≠ 72 → a ≠ 75 → a ≠ 76 → a ≠ 77 → τ1 a = τ a := by
      intro a h1 h2 h3 h4
      rw [hτ1]
      simp only [update_of_ne h1, update_of_ne h2, update_of_ne h3, update_of_ne h4]
    have q76 : τ1 76 = if v ∈ cov then ((up v + 1 : ℕ) : ℤ) else 0 := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q77 : τ1 77 = ((v + 1 : ℕ) : ℤ) := by rw [hτ1, update_self]
    have q72 : τ1 72 = (v : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    -- the state after the node has been treated
    obtain ⟨Goal, hGoal⟩ : ∃ Goal : ℕ → Regs → Prop, Goal = fun t σ' =>
        t + 30 * (ql.length - (i + 1)) +
          20 * (enc (((ql.drop (i + 1)).filter (isRoot cov up)).map memb)).length ≤ Φ i + 22 - 30 ∧
        CFrame n H0 T wp σ σ' ∧
        (∀ a, a < 22 ∨ (24 ≤ a ∧ a < 71) ∨ (H0 ≤ a ∧ a < H0 + 13 * n) → σ' a = σ a) ∧
        σ' 71 = (i : ℤ) ∧ σ' 3 = ((1 : ℕ) : ℤ) ∧
        Seg σ' wp (enc (((ql.take (i + 1)).filter (isRoot cov up)).map memb)) ∧
        σ' 22 = ((wp + (enc (((ql.take (i + 1)).filter (isRoot cov up)).map memb)).length : ℕ) : ℤ) ∧
        σ' 23 = ((c0 + ((ql.take (i + 1)).filter (isRoot cov up)).length : ℕ) : ℤ) := ⟨_, rfl⟩
    have hΦi : Φ i = 30 * (ql.length - i) +
        20 * (enc (((ql.drop i).filter (isRoot cov up)).map memb)).length := by rw [hΦ]
    have hskip : isRoot cov up v = false → ∀ t ≤ 22, ∀ σ' : Regs,
        (∀ a, a ≠ 72 → a ≠ 75 → a ≠ 76 → a ≠ 77 → σ' a = τ a) → Goal t σ' := by
      intro hnr t ht σ' e
      have f1 : (ql.take (i + 1)).filter (isRoot cov up) = (ql.take i).filter (isRoot cov up) := by
        rw [htake, List.filter_append]; simp [hnr]
      have f2 : (ql.drop i).filter (isRoot cov up) = (ql.drop (i + 1)).filter (isRoot cov up) := by
        rw [hdrop, List.filter_cons]; simp [hnr]
      rw [hGoal]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hΦi, f2]; omega
      · refine fc.trans (fun a h1 _ _ _ => e a (by omega) (by omega) (by omega) (by omega))
      · intro a ha
        rw [e a (by omega) (by omega) (by omega) (by omega)]; exact kp a ha
      · rw [e 71 (by omega) (by omega) (by omega) (by omega)]; exact h71
      · rw [e 3 (by omega) (by omega) (by omega) (by omega)]; exact t3
      · rw [f1]
        refine hseg.congr (fun b h1 _ => e b (by omega) (by omega) (by omega) (by omega))
      · rw [f1, e 22 (by omega) (by omega) (by omega) (by omega)]; exact t22
      · rw [f1, e 23 (by omega) (by omega) (by omega) (by omega)]; exact t23
    have hif : Runs V (.ifle 76 77 (.ifle 77 76 emitClass .skip) .skip) τ1 Goal := by
      have hne : ¬ (v ∈ cov ∧ up v = v) → isRoot cov up v = false := fun h => decide_eq_false h
      refine r_ifle (fun h1 => ?_) (fun h1 => ?_)
      swap
      · refine r_skip (hskip (hne (fun h => ?_)) _ (by omega) τ1 e1)
        rw [q76, q77, if_pos h.1, h.2] at h1
        exact h1 le_rfl
      refine r_ifle (fun h2 => ?_) (fun h2 => ?_)
      swap
      · refine r_skip (hskip (hne (fun h => ?_)) _ (by omega) τ1 e1)
        rw [q76, q77, if_pos h.1, h.2] at h2
        exact h2 le_rfl
      have hvr : v ∈ cov ∧ up v = v := by
        rw [q76, q77] at h1
        rw [q76, q77] at h2
        by_cases hc : v ∈ cov
        · rw [if_pos hc] at h1 h2
          exact ⟨hc, by omega⟩
        · rw [if_neg hc] at h2
          omega
      have hisr : isRoot cov up v = true := decide_eq_true hvr
      have hrv : rep v = v := u.root v hvr.1 hvr.2
      obtain ⟨hnd, htf⟩ := hm v hvr.1 hrv
      have hsz : sz v = (memb v).length := by
        rw [u.sz_root v hvr.1 hvr.2, ← htf, List.toFinset_card_of_nodup hnd]
      have hszn : sz v ≤ n := le_trans (u.sz_le v hvr.1) hTn
      have hmn : ∀ w ∈ memb v, w < n := by
        intro w hw
        have : w ∈ cls cov rep v := htf ▸ List.mem_toFinset.2 hw
        exact g.sub w (u.sub (mem_cls.1 this).1)
      have f1 : (ql.take (i + 1)).filter (isRoot cov up)
          = (ql.take i).filter (isRoot cov up) ++ [v] := by
        rw [htake, List.filter_append]; simp [hisr]
      have f2 : (ql.drop i).filter (isRoot cov up)
          = v :: (ql.drop (i + 1)).filter (isRoot cov up) := by
        rw [hdrop, List.filter_cons]; simp [hisr]
      obtain ⟨old, hold⟩ : ∃ old, old = enc (((ql.take i).filter (isRoot cov up)).map memb) :=
        ⟨_, rfl⟩
      rw [← hold] at hseg t22
      have hnew : enc (((ql.take (i + 1)).filter (isRoot cov up)).map memb)
          = (old ++ [(memb v).length]) ++ memb v := by
        rw [f1, List.map_append, enc_append, ← hold]
        simp [enc]
      have hroom' : wp + old.length + 1 + (memb v).length ≤ H0 + 15 * n + 8 := by
        have := hbound _ (List.take_sublist (i + 1) ql)
        rw [hnew] at this
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hrlen : ((ql.take i).filter (isRoot cov up)).length ≤ n := by
        refine le_trans (List.length_filter_le _ _) ?_
        refine le_trans (List.length_take_le' _ _) (by omega)
      have r12 : τ1 12 = ((H0 + 7 * n : ℕ) : ℤ) := by
        rw [e1 12 (by omega) (by omega) (by omega) (by omega)]; exact t12
      have r16 : τ1 16 = ((H0 + 11 * n : ℕ) : ℤ) := by
        rw [e1 16 (by omega) (by omega) (by omega) (by omega)]; exact t16
      have r3 : τ1 3 = ((1 : ℕ) : ℤ) := by
        rw [e1 3 (by omega) (by omega) (by omega) (by omega)]; exact t3
      have r22 : τ1 22 = ((wp + old.length : ℕ) : ℤ) := by
        rw [e1 22 (by omega) (by omega) (by omega) (by omega)]; exact t22
      have r23 : τ1 23 = ((c0 + ((ql.take i).filter (isRoot cov up)).length : ℕ) : ℤ) := by
        rw [e1 23 (by omega) (by omega) (by omega) (by omega)]; exact t23
      have esz : τ1 (H0 + 7 * n + v) = (sz v : ℤ) := by
        rw [e1 _ (by omega) (by omega) (by omega) (by omega), kp _ (by omega)]
        exact m.sz_mem v hvr.1
      have emhd : τ1 (H0 + 11 * n + v) = σ (H0 + 11 * n + v) := by
        rw [e1 _ (by omega) (by omega) (by omega) (by omega), kp _ (by omega)]
      unfold emitClass
      obtain ⟨x, hx⟩ : ∃ x, x = wp + old.length := ⟨_, rfl⟩
      rw [← hx] at r22
      refine r_seq (r_addN (H0 + 7 * n) v r12 q72 (by omega) ?_)
      refine r_seq (r_loadN (H0 + 7 * n + v) (sz v : ℤ) (update_self ..)
        (by simp (disch := omega) only [update_of_ne, esz]) ?_)
      refine r_seq (r_storeN x (sz v : ℤ) (by simp (disch := omega) only [update_of_ne, r22])
        (update_self ..) ?_)
      refine r_seq (r_addN x 1 (by simp (disch := omega) only [update_of_ne, r22])
        (by simp (disch := omega) only [update_of_ne, r3]) (by omega) ?_)
      refine r_seq (r_addN (c0 + ((ql.take i).filter (isRoot cov up)).length) 1
        (by simp (disch := omega) only [update_of_ne, r23])
        (by simp (disch := omega) only [update_of_ne, r3]) (by omega) ?_)
      refine r_seq (r_addN (H0 + 11 * n) v (by simp (disch := omega) only [update_of_ne, r16])
        (by simp (disch := omega) only [update_of_ne, q72]) (by omega) ?_)
      refine r_seq (r_loadN (H0 + 11 * n + v) (σ (H0 + 11 * n + v)) (update_self ..)
        (by simp (disch := omega) only [update_of_ne, emhd]) ?_)
      obtain ⟨τ2, hτ2⟩ : ∃ τ2, τ2 = update (update (update (update (update (update (update τ1 75
          ((H0 + 7 * n + v : ℕ) : ℤ)) 76 (sz v : ℤ)) x (sz v : ℤ)) 22 ((x + 1 : ℕ) : ℤ)) 23
          ((c0 + ((ql.take i).filter (isRoot cov up)).length + 1 : ℕ) : ℤ)) 73
          ((H0 + 11 * n + v : ℕ) : ℤ)) 73 (σ (H0 + 11 * n + v)) := ⟨_, rfl⟩
      rw [← hτ2]
      have e2 : ∀ a, a ≠ 22 → a ≠ 23 → a ≠ 73 → a ≠ 75 → a ≠ 76 → a ≠ x → τ2 a = τ1 a := by
        intro a h1 h2 h3 h4 h5 h6
        rw [hτ2]
        simp only [update_of_ne h1, update_of_ne h2, update_of_ne h3, update_of_ne h4,
          update_of_ne h5, update_of_ne h6]
      have e2t : ∀ a, a ≠ 22 → a ≠ 23 → a ≠ 72 → a ≠ 73 → a ≠ 75 → a ≠ 76 → a ≠ 77 → a ≠ x →
          τ2 a = τ a := by
        intro a h1 h2 h3 h4 h5 h6 h7 h8
        rw [e2 a h1 h2 h4 h5 h6 h8, e1 a h3 h5 h6 h7]
      have xv : τ2 x = (sz v : ℤ) := by
        rw [hτ2]; simp (disch := omega) only [update_of_ne, update_self]
      have s22 : τ2 22 = ((wp + (old ++ [(memb v).length]).length : ℕ) : ℤ) := by
        rw [List.length_append, List.length_singleton, ← Nat.add_assoc, ← hx, hτ2]
        simp (disch := omega) only [update_of_ne, update_self]
      have s73 : NList τ2 (H0 + 12 * n) (τ2 73) (memb v) := by
        have e : τ2 73 = σ (H0 + 11 * n + v) := by rw [hτ2, update_self]
        rw [e]
        refine (hmem v hvr.1 hrv).congr (fun w hw => ?_)
        have := hmn w hw
        rw [e2t _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]
        exact kp _ (by omega)
      have sseg : Seg τ2 wp (old ++ [(memb v).length]) := by
        refine (hseg.congr (fun b h1 h2 => ?_)).snoc ?_
        · exact e2t b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)
        · rw [← hx, xv, hsz]
      have c17 : τ2 17 = ((H0 + 12 * n : ℕ) : ℤ) := by
        rw [e2t 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact t17
      have c3 : τ2 3 = ((1 : ℕ) : ℤ) := by
        rw [e2t 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact t3
      have c19 : τ2 19 = 0 := by
        rw [e2t 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact t19
      refine r_mono (outMem_spec M (wp := wp) (memb v) hmn (old ++ [(memb v).length]) c3 c19 c17
        s22 sseg s73 hwp (by rw [List.length_append, List.length_singleton]; omega)) ?_
      rintro t σ' ⟨ht, hs', h22', e'⟩
      have e'' : ∀ a, a ≠ 22 → a ≠ 73 → a ≠ 74 → a ≠ 75 → a < wp → σ' a = τ2 a := by
        intro a h1 h2 h3 h4 h5
        exact e' a h1 h2 h3 h4 (by omega)
      have ereg : ∀ a, a < 22 ∨ (24 ≤ a ∧ a < 71) ∨ (H0 ≤ a ∧ a < H0 + 13 * n) → σ' a = σ a := by
        intro a ha
        rw [e'' a (by omega) (by omega) (by omega) (by omega) (by omega),
          e2t a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)]
        exact kp a ha
      rw [hGoal]
      refine ⟨?_, ?_, ereg, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hΦi, f2, List.map_cons]
        have : (enc (memb v :: ((ql.drop (i + 1)).filter (isRoot cov up)).map memb)).length
            = (memb v).length + 1 +
              (enc (((ql.drop (i + 1)).filter (isRoot cov up)).map memb)).length := by
          simp [enc]; omega
        rw [this]
        omega
      · refine fc.trans (fun a h1 h2 h3 h4 => ?_)
        have hb := hbound _ (List.take_sublist (i + 1) ql)
        rw [hnew] at hb
        simp only [List.length_append, List.length_singleton] at hb
        have ha : a ≠ x ∧ (a < wp + (old ++ [(memb v).length]).length ∨
            wp + (old ++ [(memb v).length]).length + (memb v).length ≤ a) ∨
            (a = 71 ∨ a = 72 ∨ (73 ≤ a ∧ a < 78)) := by
          rw [List.length_append, List.length_singleton]
          omega
        rcases ha with ⟨ha1, ha2⟩ | ha
        · by_cases hr : a = 71 ∨ a = 72 ∨ (73 ≤ a ∧ a < 78)
          · omega
          rw [e' a (by omega) (by omega) (by omega) (by omega) ha2,
            e2t a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ha1]
        · omega
      · rw [e'' 71 (by omega) (by omega) (by omega) (by omega) (by omega),
          e2t 71 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)]
        exact h71
      · rw [e'' 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact c3
      · rw [hnew]; exact hs'
      · rw [hnew]; exact h22'
      · rw [e'' 23 (by omega) (by omega) (by omega) (by omega) (by omega), f1,
          List.length_append, List.length_singleton, ← Nat.add_assoc, hτ2]
        simp (disch := omega) only [update_of_ne, update_self]
    refine r_seq (r_mono hif ?_)
    rintro t σ' hG
    rw [hGoal] at hG
    obtain ⟨ht, f', kp', s71, s3, hs', h22', h23'⟩ := hG
    refine r_addN i 1 s71 s3 (by omega) ?_
    have f2 : CFrame n H0 T wp σ' (update σ' 71 ((i + 1 : ℕ) : ℤ)) :=
      fun a h1 _ _ _ => update_of_ne (by omega) ..
    refine ⟨Φ (i + 1), ⟨f'.trans f2, ?_, i + 1, by omega, update_self .., ?_, ?_, ?_, le_rfl⟩, ?_⟩
    · intro a ha
      rw [update_of_ne (by omega)]; exact kp' a ha
    · exact hs'.congr (fun b h1 _ => update_of_ne (by omega) ..)
    · rw [update_of_ne (by omega)]; exact h22'
    · rw [update_of_ne (by omega)]; exact h23'
    · have e : Φ (i + 1) = 30 * (ql.length - (i + 1)) +
          20 * (enc (((ql.drop (i + 1)).filter (isRoot cov up)).map memb)).length := by rw [hΦ]
      omega
  · rintro t p τ ⟨fc, kp, i, hi', h71, hseg, t22, t23, hp⟩ hnlt ht
    have t31 : τ 31 = (ql.length : ℤ) := by rw [kp 31 (by omega)]; exact Q.cnt
    have hie : i = ql.length := by
      rw [h71, t31] at hnlt
      have : ¬ i < ql.length := by exact_mod_cast hnlt
      omega
    rw [hie, List.take_length] at hseg t22 t23
    refine ⟨?_, fc, fun a h1 h2 => kp a (by omega), hseg, t22, t23⟩
    have h0 : Φ 0 = 30 * ql.length + 20 * (enc ((ql.filter (isRoot cov up)).map memb)).length := by
      rw [hΦ]; simp
    have := hbound ql (List.Sublist.refl _)
    omega

/-! ## The whole procedure -/

/-- The region procedure appends to the output the encoding of the regions of a final state. -/
theorem chk_core_spec (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ) (h25 : σ 25 = (r : ℤ)) (h26 : σ 26 = (pr r : ℤ))
    (hst : ∀ v < n, v ∉ T → σ (H0 + 3 * n + v) ≠ (j : ℤ))
    (hup : ∀ v ∈ T, σ (H0 + 6 * n + v) = 0) (hmhd : ∀ v ∈ T, σ (H0 + 11 * n + v) = 0)
    {wp c0 : ℕ} (h22 : σ 22 = (wp : ℤ)) (h23 : σ 23 = (c0 : ℤ)) (hwp : H0 + 13 * n ≤ wp)
    (hroom : wp + 2 * T.card ≤ H0 + 15 * n + 8) (hc0 : c0 ≤ 2 * n) :
    Runs V core σ (fun t σ' => t ≤ 20 * mc n * wsum T adj fl + 40 ∧ CFrame n H0 T wp σ σ' ∧
      (∀ v ∈ T, σ' (H0 + 3 * n + v) = (j : ℤ)) ∧
      ∃ L : List (List ℕ), (∀ R ∈ L, R.Nodup) ∧ (L.map List.toFinset).Nodup ∧
        Outcome adj path (init T (fun v => dF v ≤ k)) (L.map List.toFinset).toFinset ∧
        (∀ R ∈ L, R ≠ [] ∧ ∀ v ∈ R, v ∈ T) ∧ (enc L).length ≤ 2 * T.card ∧ L.length ≤ T.card ∧
        Seg σ' wp (enc L) ∧ σ' 22 = ((wp + (enc L).length : ℕ) : ℤ) ∧
        σ' 23 = ((c0 + L.length : ℕ) : ℤ)) := by
  have g := M.inst
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hlo := M.lo_le
  have hwp128 : 128 ≤ wp := by omega
  have statF : ∀ σ' : Regs, CFrame n H0 T wp σ σ' → Stat n H0 k j lo hi T adj fl dF σ' :=
    fun σ' f => f.stat S g.sub hTn hH hlo hwp (by omega)
  unfold core
  -- search
  refine r_seq (r_mono (bfs_spec M S h25 h26) ?_)
  rintro t1 σ1 ⟨ht1, f1, ql, Q1, hql⟩
  have hmemT : ∀ v, v ∈ ql ↔ v ∈ T := fun v => by rw [← hql, List.mem_toFinset]
  have c1 : CFrame n H0 T wp σ σ1 := f1.core hH
  have S1 := statF σ1 c1
  have hup1 : ∀ v ∈ T, σ1 (H0 + 6 * n + v) = 0 := by
    intro v hv
    have := g.sub v hv
    rw [f1 _ (by omega) (fun w hw => by have := g.sub w hw; omega) (by omega)]
    exact hup v hv
  -- initial regions
  refine r_seq (r_mono (initCov_spec M S1 Q1 hql hup1) ?_)
  rintro t2 σ2 ⟨ht2, f2, p2, cov, up, rep, sz, top, qc, u, m, hfam⟩
  have c2 : CFrame n H0 T wp σ σ2 := c1.trans (f2 wp)
  have S2 := statF σ2 c2
  -- stamps
  have keepSt : ∀ τ : Regs, (∀ v < n, τ (H0 + 3 * n + v) = σ1 (H0 + 3 * n + v)) →
      ∀ v < n, τ (H0 + 3 * n + v) = (j : ℤ) ↔ v ∈ T := by
    intro τ e v hv
    rw [e v hv]
    constructor
    · intro h
      by_contra hvT
      refine hst v hv hvT ?_
      rw [← h]
      refine (f1 _ (by omega) (fun w hw => ?_) (by omega)).symm
      have := g.sub w hw
      have : w ≠ v := fun e => hvT (e ▸ hw)
      omega
    · intro hvT
      exact Q1.st v ((hmemT v).2 hvT)
  have st2 : ∀ v < n, σ2 (H0 + 3 * n + v) = σ1 (H0 + 3 * n + v) :=
    fun v hv => p2 _ (by omega)
  have P0 : PState n H0 T pr dep adj path (init T (fun v => dF v ≤ k)) σ2 cov up rep sz top qc :=
    ⟨u, m, hfam ▸ .refl⟩
  refine r_seq (r_mono (process_spec M S2 (keepSt σ2 st2) P0) ?_)
  rintro t3 σ3 ⟨ht3, f3, cov', up', rep', sz', top', qc', P, hout⟩
  have c3 : CFrame n H0 T wp σ σ3 := c2.trans f3.core
  have S3 := statF σ3 c3
  have p3 : Pres n H0 σ2 σ3 := f3.pres g.sub hH
  have p13 : Pres n H0 σ1 σ3 := fun a ha => (p3 a ha).trans (p2 a (by omega))
  have Q3 : QMem n H0 j pr dep T ql σ3 :=
    Q1.frame g.sub hTn hH (p13 31 (by omega)) (fun a ha => p13 a (by omega))
  have hmhd3 : ∀ v ∈ T, σ3 (H0 + 11 * n + v) = 0 := by
    intro v hv
    have := g.sub v hv
    rw [p13 _ (by omega), f1 _ (by omega) (fun w hw => by have := g.sub w hw; omega) (by omega)]
    exact hmhd v hv
  have u' := P.uf
  refine r_seq (r_mono (members_spec M S3 Q3 hql u' P.mem hmhd3) ?_)
  rintro t4 σ4 ⟨ht4, f4, e31, emem, ereg, hlists⟩
  have c4 : CFrame n H0 T wp σ σ4 := c3.trans (f4 wp)
  have S4 := statF σ4 c4
  have Q4 : QMem n H0 j pr dep T ql σ4 :=
    Q3.frame g.sub hTn hH e31 (fun a ha => emem a (by omega) (by omega))
  have m4 : UMem n H0 T pr dep σ4 cov' up' sz' top' qc' :=
    P.mem.frame g.sub u'.sub (le_trans (P.mem.len_le u'.sub) hTn) hH
      (ereg 41 (by omega)) (fun a h1 h2 _ => emem a (by omega) h2)
  have hex : ∀ d, ∃ l : List ℕ, d ∈ cov' → rep' d = d →
      NList σ4 (H0 + 12 * n) (σ4 (H0 + 11 * n + d)) l ∧ l.Nodup ∧ l.toFinset = cls cov' rep' d := by
    intro d
    by_cases h : d ∈ cov' ∧ rep' d = d
    · obtain ⟨l, hl⟩ := hlists d h.1 h.2
      exact ⟨l, fun _ _ => hl⟩
    · exact ⟨[], fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose memb hmemb using hex
  have low : ∀ a, a = 22 ∨ a = 23 → σ4 a = σ a := by
    intro a ha
    rw [ereg a (by omega), f3 a (by omega) (fun v _ => by omega) (by omega), p2 a (by omega),
      f1 a (by omega) (fun v _ => by omega) (by omega)]
  have e22 : σ4 22 = (wp : ℤ) := by rw [low 22 (by omega)]; exact h22
  have e23 : σ4 23 = (c0 : ℤ) := by rw [low 23 (by omega)]; exact h23
  refine r_mono (emit_spec M S4 Q4 hql u' m4 memb (fun d h1 h2 => (hmemb d h1 h2).2)
    (fun d h1 h2 => (hmemb d h1 h2).1) e22 e23 hwp hroom hc0) ?_
  rintro t5 σ5 ⟨ht5, f5, k5, hseg, h22', h23'⟩
  set R := ql.filter (isRoot cov' up') with hR
  have hRroot : ∀ d ∈ R, d ∈ cov' ∧ rep' d = d := by
    intro d hd
    have := of_decide_eq_true (List.mem_filter.1 hd).2
    exact ⟨this.1, u'.root d this.1 this.2⟩
  have hRnd : R.Nodup := Q1.nodup.filter _
  have hLmap : (R.map memb).map List.toFinset = R.map (cls cov' rep') := by
    rw [List.map_map]
    exact List.map_congr_left (fun d hd => (hmemb d (hRroot d hd).1 (hRroot d hd).2).2.2)
  have hfinal : ((R.map memb).map List.toFinset).toFinset = fam cov' rep' := by
    rw [hLmap]
    ext Q
    rw [List.mem_toFinset, List.mem_map, mem_fam]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d, (hRroot d hd).1, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      have h1 := u'.rep_cov v hv
      refine ⟨rep' v, List.mem_filter.2 ⟨(hmemT _).2 (u'.sub h1),
        decide_eq_true ⟨h1, u'.up_rep v hv⟩⟩, u'.cls_rep hv⟩
  have hbnd := enc_bound u' memb (fun d h1 h2 => (hmemb d h1 h2).2) R hRnd hRroot
  have hstamp : ∀ v ∈ T, σ5 (H0 + 3 * n + v) = (j : ℤ) := by
    intro v hv
    have := g.sub v hv
    rw [k5 _ (by omega) (by omega), emem _ (by omega) (by omega), p3 _ (by omega),
      p2 _ (by omega)]
    exact Q1.st v ((hmemT v).2 hv)
  refine ⟨?_, c4.trans f5, hstamp, R.map memb, ?_, ?_, ?_, ?_, hbnd, ?_, hseg, h22', ?_⟩
  · have hsum : (∑ v ∈ T, (25 * (fl v).length + 20)) ≤ 25 * wsum T adj fl := by
      unfold wsum
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun v _ => by omega)
    have hcard : T.card ≤ wsum T adj fl := by
      unfold wsum
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum (fun v _ => by omega)
    have hmc : 100 ≤ mc n := by unfold mc; omega
    have hfc : fc n + 25 ≤ mc n := by unfold mc; omega
    have hpw : (∑ v ∈ T, pw n adj v) ≤ 2 * mc n * wsum T adj fl := by
      unfold wsum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun v _ => ?_)
      unfold pw
      have h1 : (adj v).length * (mc n + 30) ≤ (adj v).length * (2 * mc n) :=
        Nat.mul_le_mul_left _ (by omega)
      have e : 2 * mc n * ((adj v).length + (fl v).length + 1)
          = (adj v).length * (2 * mc n) + (fl v).length * (2 * mc n) + 2 * mc n := by ring
      omega
    have h1 : mc n * T.card ≤ mc n * wsum T adj fl := Nat.mul_le_mul_left _ hcard
    have h2 : T.card * (fc n + 25) ≤ mc n * wsum T adj fl := by
      rw [Nat.mul_comm (mc n)]
      exact Nat.mul_le_mul hcard hfc
    have h3 : 100 * wsum T adj fl ≤ mc n * wsum T adj fl := Nat.mul_le_mul_right _ hmc
    have e1 : 2 * T.card * mc n = 2 * (mc n * T.card) := by ring
    have e2 : 2 * mc n * wsum T adj fl = 2 * (mc n * wsum T adj fl) := by ring
    have e3 : 20 * mc n * wsum T adj fl = 20 * (mc n * wsum T adj fl) := by ring
    omega
  · intro l hl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hl
    exact (hmemb d (hRroot d hd).1 (hRroot d hd).2).2.1
  · rw [hLmap]
    refine List.Nodup.map_on (fun a ha b hb e => ?_) hRnd
    have h1 : a ∈ cls cov' rep' b := e ▸ self_mem_cls (hRroot a ha).1
    have := (mem_cls.1 h1).2
    rwa [(hRroot a ha).2, (hRroot b hb).2] at this
  · rw [hfinal]; exact hout
  · intro l hl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hl
    have h := (hmemb d (hRroot d hd).1 (hRroot d hd).2).2.2
    refine ⟨fun e => ?_, fun v hv => ?_⟩
    · have : d ∈ (memb d).toFinset := h ▸ self_mem_cls (hRroot d hd).1
      rw [e] at this
      simp at this
    · have : v ∈ cls cov' rep' d := h ▸ List.mem_toFinset.2 hv
      exact u'.sub (mem_cls.1 this).1
  · rw [List.length_map]
    exact nodup_len_le hRnd (fun v hv => u'.sub (hRroot v hv).1)
  · rw [List.length_map]; exact h23'

end
end MinDegST.Reg
end

theorem solution : type_of% @MinDegST.Reg.chk_core_spec := @MinDegST.Reg.chk_core_spec
