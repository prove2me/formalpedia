-- Prove2me | solution 1 for QNonlinSingle.lemma_S8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:01:12.748037+00:00
-- url     : https://prove2.me/submissions/d953862b-e8c8-4efb-a3ee-44799c7dc3a8

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_c0.hex_20.Def_QNonlinSingle_Design
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
import Theorems.hex_6e.hex_e6.Thm_SubsysComplexity_Moments_eq_C38
open MeasureTheory Matrix
open scoped ComplexOrder

attribute [-instance] QAdvFew.PoQOracle.Supplement.instMeasurableUnitaryGroup

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

open QNonlinSingle
open RandomGateDesign.MasterBound

namespace S3Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Σ_i ∏_l A_{π l}(i_{π l}, i_l)`. -/
def pt {m : ℕ} (A : Fin m → Matrix ι ι ℂ) (π : Equiv.Perm (Fin m)) : ℂ :=
  ∑ i : Fin m → ι, ∏ l, A (π l) (i (π l)) (i l)

lemma permTrace_eq_pt {m : ℕ} (A : Fin m → Matrix ι ι ℂ) (π : Equiv.Perm (Fin m)) :
    permTrace A π = pt A π := by
  unfold permTrace pt
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorProd, permOp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single (i ∘ π.symm)]
  · rw [if_pos rfl, mul_one]
    rw [← Equiv.prod_comp π]
    simp
  · intro j _ hj; rw [if_neg hj, mul_zero]
  · simp

lemma pt_zero {m : ℕ} (A : Fin (m + 1) → Matrix ι ι ℂ) (σ : Equiv.Perm (Fin m)) :
    pt A (Equiv.Perm.decomposeFin.symm (0, σ)) = (A 0).trace * pt (fun j => A j.succ) σ := by
  unfold pt
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => ι)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_self, Equiv.refl_apply, Fin.cons_zero, Fin.cons_succ]
  rw [Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i0 _ => ?_)
  rw [Finset.mul_sum]
  rfl

lemma pt_succ {m : ℕ} (A : Fin (m + 1) → Matrix ι ι ℂ) (q : Fin m) (σ : Equiv.Perm (Fin m)) :
    pt A (Equiv.Perm.decomposeFin.symm (q.succ, σ)) =
      pt (Function.update (fun j => A j.succ) q (A q.succ * A 0)) σ := by
  unfold pt
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => ι)), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i' _ => ?_)
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Fin.cons_zero, Fin.cons_succ]
  set j0 := σ.symm q with hj0
  have hσj0 : σ j0 = q := by rw [hj0, Equiv.apply_symm_apply]
  have hne : ∀ j, j ≠ j0 → σ j ≠ q := by
    intro j hj h; apply hj; rw [hj0, ← h, Equiv.symm_apply_apply]
  have hsw : ∀ j, j ≠ j0 → Equiv.swap 0 q.succ (σ j).succ = (σ j).succ := by
    intro j hj
    apply Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
    intro h; exact hne j hj (Fin.succ_injective _ h)
  have hsw0 : Equiv.swap 0 q.succ (σ j0).succ = 0 := by rw [hσj0, Equiv.swap_apply_right]
  have hL : ∀ i0 : ι, ∏ j, A (Equiv.swap 0 q.succ (σ j).succ)
      ((Fin.cons i0 i' : Fin (m + 1) → ι) (Equiv.swap 0 q.succ (σ j).succ)) (i' j) =
      A 0 i0 (i' j0) * ∏ j ∈ Finset.univ.erase j0,
        Function.update (fun j => A j.succ) q (A q.succ * A 0) (σ j) (i' (σ j)) (i' j) := by
    intro i0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), hsw0, Fin.cons_zero]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' : j ≠ j0 := Finset.ne_of_mem_erase hj
    rw [hsw j hj', Fin.cons_succ, Function.update_of_ne (hne j hj')]
  simp only [hL]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), hσj0, Function.update_self,
    Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i0 _ => ?_)
  ring

lemma pt_fin_zero (A : Fin 0 → Matrix ι ι ℂ) (π : Equiv.Perm (Fin 0)) : pt A π = 1 := by
  unfold pt
  simp


lemma pt_one {m : ℕ} (A : Fin m → Matrix ι ι ℂ) : pt A 1 = ∏ l, (A l).trace := by
  unfold pt
  simp only [Equiv.Perm.coe_one, id_eq, Matrix.trace, Matrix.diag]
  rw [Finset.prod_univ_sum]
  simp [Fintype.piFinset_univ]

lemma pt_const_conj {m : ℕ} (ρ : Matrix ι ι ℂ) (g π : Equiv.Perm (Fin m)) :
    pt (fun _ => ρ) (g * π * g⁻¹) = pt (fun _ => ρ) π := by
  unfold pt
  have h1 : ∀ i : Fin m → ι, ∏ l, ρ (i ((g * π * g⁻¹) l)) (i l) =
      ∏ l, ρ ((i ∘ g) (π l)) ((i ∘ g) l) := by
    intro i
    rw [← Equiv.prod_comp g]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    simp [Equiv.Perm.mul_apply]
  simp only [h1]
  let e : (Fin m → ι) ≃ (Fin m → ι) :=
    { toFun := fun i => i ∘ g
      invFun := fun i => i ∘ g.symm
      left_inv := fun i => by funext x; simp
      right_inv := fun i => by funext x; simp }
  exact Equiv.sum_comp e (fun i' => ∏ l, ρ (i' (π l)) (i' l))

lemma cycleRange_succ_eq {k : ℕ} (i : Fin (k + 1)) :
    (Fin.cycleRange i.succ : Equiv.Perm (Fin (k + 2))) =
      Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)).succ, Fin.cycleRange i) := by
  ext j : 1
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cycleRange_of_lt (Fin.succ_pos i)]
    simp
  · rw [Equiv.Perm.decomposeFin_symm_apply_succ]
    rcases lt_trichotomy j i with h | h | h
    · have hjl : j < Fin.last k := lt_of_lt_of_le h (Fin.le_last i)
      have hv1 : ((j + 1 : Fin (k + 1)) : ℕ) = j + 1 := Fin.val_add_one_of_lt hjl
      have hjl' : j.succ < Fin.last (k + 1) := by
        rw [Fin.lt_def]; simp; omega
      have hv2 : ((j.succ + 1 : Fin (k + 2)) : ℕ) = j + 2 := by
        rw [Fin.val_add_one_of_lt hjl']; simp
      rw [Fin.cycleRange_of_lt (Fin.succ_lt_succ_iff.2 h), Fin.cycleRange_of_lt h]
      have h1 : (j + 1).succ ≠ 0 := Fin.succ_ne_zero _
      have h2 : (j + 1).succ ≠ (0 : Fin (k + 1)).succ := by
        intro h'
        have hv := congrArg Fin.val h'
        simp only [Fin.val_succ, Fin.val_zero] at hv
        omega
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      ext
      rw [hv2, Fin.val_succ, hv1]
    · subst h
      rw [Fin.cycleRange_self, Fin.cycleRange_self, Equiv.swap_apply_right]
    · rw [Fin.cycleRange_of_gt (Fin.succ_lt_succ_iff.2 h), Fin.cycleRange_of_gt h]
      have h1 : j.succ ≠ 0 := Fin.succ_ne_zero _
      have h2 : j.succ ≠ (0 : Fin (k + 1)).succ := by
        intro h'
        have := Fin.succ_injective _ h'
        rw [this] at h
        exact absurd h (Fin.not_lt_zero i)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

section cyc

variable (ρ : Matrix ι ι ℂ) (hρ1 : ρ.trace = 1)
include hρ1

lemma pt_cycleRange : ∀ (k : ℕ) (i : Fin (k + 1)) (a : ℕ),
    pt (fun l : Fin (k + 1) => if l = 0 then ρ ^ a else ρ) (Fin.cycleRange i) =
      (ρ ^ (a + i)).trace := by
  intro k
  induction k with
  | zero =>
    intro i a
    have hi : i = 0 := by ext; have := i.isLt; simp only [Fin.val_zero]; omega
    subst hi
    rw [Fin.cycleRange_zero, pt_one]
    simp
  | succ k ih =>
    intro i a
    refine Fin.cases ?_ (fun i' => ?_) i
    · rw [Fin.cycleRange_zero, pt_one, Fin.prod_univ_succ]
      simp [Fin.succ_ne_zero, hρ1]
    · rw [cycleRange_succ_eq, pt_succ]
      have hfun : Function.update (fun j : Fin (k + 1) =>
          (fun l : Fin (k + 2) => if l = 0 then ρ ^ a else ρ) j.succ) 0
          ((fun l : Fin (k + 2) => if l = 0 then ρ ^ a else ρ) (0 : Fin (k + 1)).succ *
            (fun l : Fin (k + 2) => if l = 0 then ρ ^ a else ρ) 0) =
          fun l : Fin (k + 1) => if l = 0 then ρ ^ (a + 1) else ρ := by
        funext j
        by_cases hj : j = 0
        · subst hj
          rw [Function.update_self]
          simp [Fin.succ_ne_zero, pow_succ']
        · rw [Function.update_of_ne hj]
          simp [Fin.succ_ne_zero, hj]
      rw [hfun, ih i' (a + 1)]
      congr 2
      simp only [Fin.val_succ]
      ring

lemma pt_cycle {m : ℕ} (σ : Equiv.Perm (Fin m)) (hσ : σ.IsCycle) :
    pt (fun _ => ρ) σ = (ρ ^ σ.support.card).trace := by
  cases m with
  | zero => exact absurd hσ (by intro h; obtain ⟨x, _⟩ := h; exact Fin.elim0 x)
  | succ k =>
    have h2 := hσ.two_le_card_support
    have hle : σ.support.card ≤ k + 1 := by
      have := Finset.card_le_univ σ.support
      simpa using this
    set i : Fin (k + 1) := ⟨σ.support.card - 1, by omega⟩ with hi
    have hi0 : i ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp [hi] at this; omega
    have hct : (Fin.cycleRange i).cycleType = σ.cycleType := by
      rw [Fin.cycleType_cycleRange hi0, hσ.cycleType]
      congr 1
      simp [hi]; omega
    obtain ⟨g, hg⟩ := isConj_iff.1 (Equiv.Perm.isConj_iff_cycleType_eq.2 hct.symm)
    rw [← pt_const_conj ρ g σ, hg]
    have hfun : (fun _ : Fin (k + 1) => ρ) = fun l : Fin (k + 1) => if l = 0 then ρ ^ 1 else ρ := by
      funext l; split_ifs <;> simp
    rw [hfun, pt_cycleRange ρ hρ1 k i 1]
    congr 2
    simp [hi]; omega

lemma pt_split {m : ℕ} (A : Fin m → Matrix ι ι ℂ) (π : Equiv.Perm (Fin m)) (p : Fin m → Prop)
    [DecidablePred p] (hp : ∀ l, p (π l) ↔ p l) :
    pt A π = (∑ x : {l // p l} → ι, ∏ l : {l // p l},
        A (π l) (x ⟨π l, (hp l).2 l.2⟩) (x l)) *
      (∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
        A (π l) (y ⟨π l, fun h => l.2 ((hp l).1 h)⟩) (y l)) := by
  unfold pt
  rw [← Equiv.sum_comp (Equiv.piEquivPiSubtypeProd p (fun _ => ι)).symm, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [← Fintype.prod_subtype_mul_prod_subtype p]
  congr 1
  · refine Finset.prod_congr rfl (fun l _ => ?_)
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos ((hp l).2 l.2), dif_pos l.2]
  · refine Finset.prod_congr rfl (fun l _ => ?_)
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_neg (fun h => l.2 ((hp l).1 h)),
      dif_neg l.2]

lemma sum_prod_diag {S : Type} [Fintype S] [DecidableEq S] :
    ∑ y : S → ι, ∏ l : S, ρ (y l) (y l) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : S) (a : ι) => ρ a a)]
  rw [Finset.prod_const, show ∑ a, ρ a a = 1 from hρ1, one_pow]

lemma pt_disjoint {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (h : σ.Disjoint τ) :
    pt (fun _ => ρ) (σ * τ) = pt (fun _ => ρ) σ * pt (fun _ => ρ) τ := by
  classical
  let p : Fin m → Prop := fun l => σ l ≠ l
  have hσp : ∀ l, p (σ l) ↔ p l := by
    intro l; simp only [p, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  have hτfix : ∀ l, p l → τ l = l := fun l hl => (h l).resolve_left hl
  have hστ' : ∀ l, ¬ p l → σ (τ l) = τ l := by
    intro l hl
    simp only [p, ne_eq, not_not] at hl
    rcases h (τ l) with h1 | h1
    · exact h1
    · have : τ l = l := τ.injective h1
      rw [this, hl]
  have hτp : ∀ l, p (τ l) ↔ p l := by
    intro l
    by_cases hl : p l
    · rw [hτfix l hl]
    · have := hστ' l hl
      simp only [p, ne_eq, not_not] at hl ⊢
      constructor
      · intro h'; exact absurd this h'
      · intro h'; exact absurd hl h'
  have hστp : ∀ l, p ((σ * τ) l) ↔ p l := by
    intro l
    rw [Equiv.Perm.mul_apply]
    by_cases hl : p l
    · rw [hτfix l hl]; exact hσp l
    · rw [hστ' l hl]; exact hτp l
  rw [pt_split ρ hρ1 (fun _ => ρ) (σ * τ) p hστp, pt_split ρ hρ1 (fun _ => ρ) σ p hσp,
    pt_split ρ hρ1 (fun _ => ρ) τ p hτp]
  have e1 : (∑ x : {l // p l} → ι, ∏ l : {l // p l},
      (fun _ => ρ) ((σ * τ) l) (x ⟨(σ * τ) l, (hστp l).2 l.2⟩) (x l)) =
      ∑ x : {l // p l} → ι, ∏ l : {l // p l}, (fun _ => ρ) (σ l) (x ⟨σ l, (hσp l).2 l.2⟩) (x l) := by
    refine Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun l _ => ?_))
    have : (⟨(σ * τ) l, (hστp l).2 l.2⟩ : {l // p l}) = ⟨σ l, (hσp l).2 l.2⟩ := by
      apply Subtype.ext; simp only [Equiv.Perm.mul_apply, hτfix l l.2]
    rw [this]
  have e2 : (∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
      (fun _ => ρ) ((σ * τ) l) (y ⟨(σ * τ) l, fun h => l.2 ((hστp l).1 h)⟩) (y l)) =
      ∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
        (fun _ => ρ) (τ l) (y ⟨τ l, fun h => l.2 ((hτp l).1 h)⟩) (y l) := by
    refine Finset.sum_congr rfl (fun y _ => Finset.prod_congr rfl (fun l _ => ?_))
    have : (⟨(σ * τ) l, fun h => l.2 ((hστp l).1 h)⟩ : {l // ¬ p l}) =
        ⟨τ l, fun h => l.2 ((hτp l).1 h)⟩ := by
      apply Subtype.ext; simp only [Equiv.Perm.mul_apply, hστ' l l.2]
    rw [this]
  have e3 : (∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
      (fun _ => ρ) (σ l) (y ⟨σ l, fun h => l.2 ((hσp l).1 h)⟩) (y l)) = 1 := by
    rw [← sum_prod_diag ρ hρ1 (S := {l // ¬ p l})]
    refine Finset.sum_congr rfl (fun y _ => Finset.prod_congr rfl (fun l _ => ?_))
    have : (⟨σ l, fun h => l.2 ((hσp l).1 h)⟩ : {l // ¬ p l}) = l := by
      apply Subtype.ext
      have := l.2
      simp only [p, ne_eq, not_not] at this
      exact this
    rw [this]
  have e4 : (∑ x : {l // p l} → ι, ∏ l : {l // p l},
      (fun _ => ρ) (τ l) (x ⟨τ l, (hτp l).2 l.2⟩) (x l)) = 1 := by
    rw [← sum_prod_diag ρ hρ1 (S := {l // p l})]
    refine Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun l _ => ?_))
    have : (⟨τ l, (hτp l).2 l.2⟩ : {l // p l}) = l := Subtype.ext (hτfix l l.2)
    rw [this]
  rw [e1, e2, e3, e4, mul_one, one_mul]

theorem pt_eq_cycleType {m : ℕ} (π : Equiv.Perm (Fin m)) :
    pt (fun _ => ρ) π = (π.cycleType.map (fun j => (ρ ^ j).trace)).prod := by
  induction π using Equiv.Perm.cycle_induction_on with
  | base_one => rw [pt_one, Equiv.Perm.cycleType_one]; simp [hρ1]
  | base_cycles σ hσ => rw [pt_cycle ρ hρ1 σ hσ, hσ.cycleType]; simp
  | induction_disjoint σ τ hd _ hσ hτ =>
    rw [pt_disjoint ρ hρ1 σ τ hd, hσ, hτ, hd.cycleType_mul, Multiset.map_add, Multiset.prod_add]

end cyc

lemma trace_pow_real (ρ : Matrix ι ι ℂ) (hH : ρ.IsHermitian) (j : ℕ) :
    (ρ ^ j).trace = (((ρ ^ j).trace.re : ℝ) : ℂ) := by
  have h := hH.pow j
  have h2 : star (ρ ^ j).trace = (ρ ^ j).trace := by rw [← Matrix.trace_conjTranspose, h.eq]
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h2
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

lemma zeta_eq (ρ : Matrix ι ι ℂ) (hρ : IsDensity ρ) (k : ℕ) :
    zeta ρ k = ((k.factorial : ℝ))⁻¹ * ∑ π : Equiv.Perm (Fin k), cycWeight (moment ρ) π := by
  unfold zeta
  have hm1 : moment ρ 1 = 1 := by unfold moment; rw [pow_one, hρ.2]; simp
  have hterm : ∀ π : Equiv.Perm (Fin k), permTrace (fun _ => ρ) π = ((cycWeight (moment ρ) π : ℝ) : ℂ) := by
    intro π
    rw [permTrace_eq_pt, pt_eq_cycleType ρ hρ.2]
    unfold cycWeight
    rw [hm1, one_pow, mul_one]
    rw [show (((Multiset.map (moment ρ) π.cycleType).prod : ℝ) : ℂ) =
        Complex.ofRealHom (Multiset.map (moment ρ) π.cycleType).prod from rfl, map_multiset_prod,
      Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro j _
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe]
    exact trace_pow_real ρ hρ.1.1 j
  simp only [hterm]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    Complex.ofReal_re]


end S3Aux

namespace S1Aux

/-- Two left-invariant probability measures on compact groups, related by an
anti-homomorphism-like map, give the same integrals (Fubini argument). -/
theorem integral_comp_eq_of_leftInv {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [mG : MeasurableSpace G] [mH : MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    [CompactSpace G] [CompactSpace H] [SecondCountableTopology G] [SecondCountableTopology H]
    [ContinuousMul G] [ContinuousMul H]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (lam : Measure H) [IsProbabilityMeasure lam] [lam.IsMulLeftInvariant]
    (Φ : G → H) (hΦ : Continuous Φ) (Ψ : H → G) (hΦΨ : ∀ (g : G) (h : H), Φ g * h = Φ (Ψ h * g))
    (F : H → ℝ) (hF : Continuous F) :
    ∫ g, F (Φ g) ∂μ = ∫ h, F h ∂lam := by
  have hc : Continuous (Function.uncurry fun (g : G) (h : H) => F (Φ g * h)) :=
    hF.comp ((hΦ.comp continuous_fst).mul continuous_snd)
  have hint : Integrable (Function.uncurry fun (g : G) (h : H) => F (Φ g * h)) (μ.prod lam) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∫ h, F h ∂lam = ∫ g, ∫ h, F (Φ g * h) ∂lam ∂μ := by
    simp_rw [integral_mul_left_eq_self (μ := lam) F]
    simp
  have h2 : ∫ g, F (Φ g) ∂μ = ∫ h, ∫ g, F (Φ g * h) ∂μ ∂lam := by
    simp_rw [hΦΨ]
    simp_rw [integral_mul_left_eq_self (μ := μ) (fun g => F (Φ g))]
    simp
  rw [h1, h2, integral_integral_swap hint]

instance secondCountable_unitary (ι : Type) [Fintype ι] [DecidableEq ι] :
    SecondCountableTopology (Matrix.unitaryGroup ι ℂ) := by
  haveI : SecondCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-- `Fin d ≃ Fin d × Unit`. -/
def eU (d : ℕ) : Fin d ≃ Fin d × Unit := (Equiv.prodPUnit (Fin d)).symm

lemma reindex_star_mem {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (V : Matrix m m ℂ) (hV : V ∈ Matrix.unitaryGroup m ℂ) :
    Matrix.reindex e e (star V) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hV' : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  rw [Matrix.reindex_apply, Matrix.star_eq_conjTranspose (Matrix.submatrix _ _ _),
    Matrix.conjTranspose_submatrix, ← Matrix.star_eq_conjTranspose, star_star,
    Matrix.submatrix_mul_equiv, hV', Matrix.submatrix_one_equiv]

/-- `Φ(V) = reindex(V†)`. -/
def Phi (d : ℕ) (V : U d) : Matrix.unitaryGroup (Fin d × Unit) ℂ :=
  ⟨Matrix.reindex (eU d) (eU d) (star (V : Matrix (Fin d) (Fin d) ℂ)),
    reindex_star_mem _ _ V.2⟩

/-- `Ψ(W) = reindex⁻¹(W†)`. -/
def Psi (d : ℕ) (W : Matrix.unitaryGroup (Fin d × Unit) ℂ) : U d :=
  ⟨Matrix.reindex (eU d).symm (eU d).symm (star (W : Matrix (Fin d × Unit) (Fin d × Unit) ℂ)),
    reindex_star_mem _ _ W.2⟩

lemma continuous_Phi (d : ℕ) : Continuous (Phi d) := by
  unfold Phi
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.star).matrix_reindex _ _

lemma Phi_mul (d : ℕ) (V : U d) (W : Matrix.unitaryGroup (Fin d × Unit) ℂ) :
    Phi d V * W = Phi d (Psi d W * V) := by
  apply Subtype.ext
  show Matrix.reindex (eU d) (eU d) (star (V : Matrix (Fin d) (Fin d) ℂ)) *
      (W : Matrix (Fin d × Unit) (Fin d × Unit) ℂ) =
    Matrix.reindex (eU d) (eU d) (star (Matrix.reindex (eU d).symm (eU d).symm
      (star (W : Matrix (Fin d × Unit) (Fin d × Unit) ℂ)) * (V : Matrix (Fin d) (Fin d) ℂ)))
  rw [star_mul]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.submatrix_mul_equiv (e₂ := (eU d).symm)]
  simp [Matrix.submatrix_submatrix]

open QAdvFew.PoQOracle.Supplement in
lemma overlap_Phi (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (V : U d) (x : Fin d) :
    SubsysComplexity.Moments.overlap
      (SubsysComplexity.Moments.reducedState
        ((Phi d V : Matrix.unitaryGroup (Fin d × Unit) ℂ) : Matrix (Fin d × Unit) (Fin d × Unit) ℂ)
        (EuclideanSpace.single (x, ()) (1 : ℂ))) ρ = bornProb ρ V x := by
  have hR : SubsysComplexity.Moments.reducedState
        ((Phi d V : Matrix.unitaryGroup (Fin d × Unit) ℂ) : Matrix (Fin d × Unit) (Fin d × Unit) ℂ)
        (EuclideanSpace.single (x, ()) (1 : ℂ)) =
      Matrix.of fun a a' => star ((V : Matrix (Fin d) (Fin d) ℂ) x a) * (V : Matrix (Fin d) (Fin d) ℂ) x a' := by
    ext a a'
    simp [SubsysComplexity.Moments.reducedState, SubsysComplexity.Moments.ptraceB,
      SubsysComplexity.Moments.pureProj, Matrix.mul_apply, PiLp.single_apply, Phi, eU,
      Matrix.reindex_apply, Matrix.conjTranspose_apply, Matrix.star_apply]
  rw [hR]
  unfold SubsysComplexity.Moments.overlap bornProb
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

lemma continuous_overlap_pow (d k : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d × Unit)) :
    Continuous (fun W : Matrix.unitaryGroup (Fin d × Unit) ℂ =>
      SubsysComplexity.Moments.overlap
        (SubsysComplexity.Moments.reducedState (W : Matrix (Fin d × Unit) (Fin d × Unit) ℂ) ψ) ρ ^ k) := by
  unfold SubsysComplexity.Moments.overlap SubsysComplexity.Moments.reducedState
  have hW : Continuous (fun W : Matrix.unitaryGroup (Fin d × Unit) ℂ =>
      (W : Matrix (Fin d × Unit) (Fin d × Unit) ℂ)) := continuous_subtype_val
  have hM : Continuous (fun W : Matrix.unitaryGroup (Fin d × Unit) ℂ =>
      (W : Matrix (Fin d × Unit) (Fin d × Unit) ℂ) * SubsysComplexity.Moments.pureProj ψ *
        (W : Matrix (Fin d × Unit) (Fin d × Unit) ℂ)ᴴ) :=
    (hW.matrix_mul continuous_const).matrix_mul hW.matrix_conjTranspose
  have hP : Continuous (fun X : Matrix (Fin d × Unit) (Fin d × Unit) ℂ =>
      SubsysComplexity.Moments.ptraceB X) := by
    unfold SubsysComplexity.Moments.ptraceB
    refine continuous_pi fun a => continuous_pi fun a' => ?_
    exact continuous_finsetSum _ fun b _ =>
      (continuous_apply (a', b)).comp (continuous_apply (a, b))
  exact ((Complex.continuous_re.comp (((hP.comp hM).matrix_mul continuous_const).matrix_trace)).pow k)

open QAdvFew.PoQOracle.Supplement in
lemma haar_born_pow_C38 (d k : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (μH : Measure (U d)) (hH : IsHaarProb μH) (x : Fin d) :
    ∫ V, bornProb ρ V x ^ k ∂μH =
      (∑ π : Equiv.Perm (Fin k), ((Fintype.card Unit : ℝ) ^ SubsysComplexity.Moments.numCycles π *
          ((SubsysComplexity.Moments.cycleParts π).map (fun m => (ρ ^ m).trace.re)).prod)) /
        ∏ i ∈ Finset.Icc 1 k, ((Fintype.card (Fin d) * Fintype.card Unit : ℕ) + k - i : ℝ) := by
  obtain ⟨hP, hL, hR⟩ := hH
  haveI hHL : @Measure.IsMulLeftInvariant _ (instMeasurableUnitaryGroup (Fin d × Unit)) _
      (haarU (Fin d × Unit)) := by
    unfold haarU
    exact @Measure.isMulLeftInvariant_haarMeasure _ _ _ _ (instMeasurableUnitaryGroup (Fin d × Unit))
      (instBorelUnitaryGroup _) _
  have hψ : ‖(EuclideanSpace.single ((x, ()) : Fin d × Unit) (1 : ℂ))‖ = 1 := by simp
  have key := integral_comp_eq_of_leftInv (mH := instMeasurableUnitaryGroup (Fin d × Unit))
    μH (haarU (Fin d × Unit)) (Phi d) (continuous_Phi d) (Psi d) (Phi_mul d) _
    (continuous_overlap_pow d k ρ (EuclideanSpace.single (x, ()) 1))
  simp only [overlap_Phi] at key
  rw [key]
  exact SubsysComplexity.Moments.eq_C38 k _ hψ ρ ⟨hρ.1, hρ.2⟩

lemma moment_one {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) : moment ρ 1 = 1 := by
  unfold moment; rw [pow_one, hρ.2]; simp

lemma sum_parts {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (k : ℕ) :
    (∑ π : Equiv.Perm (Fin k), ((Fintype.card Unit : ℝ) ^ SubsysComplexity.Moments.numCycles π *
          ((SubsysComplexity.Moments.cycleParts π).map (fun m => (ρ ^ m).trace.re)).prod)) =
      (k.factorial : ℝ) * zeta ρ k := by
  rw [S3Aux.zeta_eq ρ hρ k, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  simp only [Fintype.card_unit, Nat.cast_one, one_pow, one_mul]
  unfold SubsysComplexity.Moments.cycleParts cycWeight
  rw [Equiv.Perm.parts_partition, Multiset.map_add, Multiset.prod_add]
  have hm1 : (ρ ^ 1).trace.re = 1 := moment_one ρ hρ
  have hm1' : moment ρ 1 = 1 := moment_one ρ hρ
  rw [hm1']
  simp only [Multiset.map_replicate, Multiset.prod_replicate, hm1, one_pow, mul_one]
  rfl

lemma prod_Icc_eq (d k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, ((Fintype.card (Fin d) * Fintype.card Unit : ℕ) + k - i : ℝ) =
      (k.factorial : ℝ) * kappa d k := by
  simp only [Fintype.card_fin, Fintype.card_unit, mul_one]
  have h1 : ∏ i ∈ Finset.Icc 1 k, ((d : ℝ) + k - i) = ∏ j ∈ Finset.range k, ((d : ℝ) + j) := by
    refine Finset.prod_nbij' (fun i => k - i) (fun j => k - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi; omega
    · intro j hj; simp only [Finset.mem_range] at hj; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [Nat.cast_sub hi.2]; ring
  rw [h1]
  have h2 : ((d.ascFactorial k : ℕ) : ℝ) = ∏ j ∈ Finset.range k, ((d : ℝ) + j) := by
    rw [Nat.ascFactorial_eq_prod_range]; push_cast; rfl
  rw [← h2, Nat.ascFactorial_eq_factorial_mul_choose', kappa, Nat.add_comm d k]
  push_cast; ring

lemma kappa_pos (d k : ℕ) (hd : 0 < d) : 0 < kappa d k := by
  unfold kappa
  have : 0 < (k + d - 1).choose k := Nat.choose_pos (by omega)
  exact_mod_cast this

lemma haar_born (d k : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (μH : Measure (U d)) (hH : IsHaarProb μH) (x : Fin d) :
    ∫ V, bornProb ρ V x ^ k ∂μH = zeta ρ k / kappa d k := by
  have hd : 0 < d := Fin.pos x
  rw [haar_born_pow_C38 d k ρ hρ μH hH x, sum_parts ρ hρ k, prod_Icc_eq d k]
  have h1 : (0 : ℝ) < k.factorial := by positivity
  have h2 := kappa_pos d k hd
  field_simp

/-- `(VρV†)_{xx}` is real for Hermitian `ρ`. -/
lemma born_ofReal {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian) (V : U d)
    (x : Fin d) :
    ((bornProb ρ V x : ℝ) : ℂ) =
      ((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)) x x := by
  have hH : ((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.star_eq_conjTranspose]
    simp [Matrix.conjTranspose_mul, hρ.eq, Matrix.mul_assoc]
  unfold bornProb
  have := hH.apply x x
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have h2 := congrArg Complex.im this
    simp only [Complex.star_def, Complex.conj_im] at h2
    linarith

lemma born_pow_eq {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian) (V : U d)
    (x : Fin d) (k : ℕ) :
    bornProb ρ V x ^ k = (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d,
      (∏ j, ρ (a j) (b j)) *
        tensorMoment k (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b)).re := by
  have h0 : ((bornProb ρ V x ^ k : ℝ) : ℂ) =
      (((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)) x x) ^ k := by
    rw [Complex.ofReal_pow, born_ofReal ρ hρ V x]
  have h1 : (((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)) x x) ^ k =
      ∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d,
        (∏ j, ρ (a j) (b j)) *
          tensorMoment k (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b) := by
    have hz : ((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)) x x =
        ∑ l, ∑ m, (V : Matrix (Fin d) (Fin d) ℂ) x l * ρ l m *
          star ((V : Matrix (Fin d) (Fin d) ℂ) x m) := by
      simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hz, ← Fin.prod_const, Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold tensorMoment
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  calc bornProb ρ V x ^ k = (((bornProb ρ V x ^ k : ℝ) : ℂ)).re := (Complex.ofReal_re _).symm
    _ = _ := by rw [h0, h1]

open scoped Matrix.Norms.L2Operator in
lemma integral_tensorMoment_entry {d : ℕ} (ν : Measure (U d)) [IsFiniteMeasure ν] (t : ℕ)
    (p q : MIdx d t) :
    ∫ V, tensorMoment t (V : Matrix (Fin d) (Fin d) ℂ) p q ∂ν = momentOp ν t p q := by
  have hcont : Continuous (fun V : U d => tensorMoment t (V : Matrix (Fin d) (Fin d) ℂ)) := by
    unfold tensorMoment
    refine continuous_matrix fun p q => ?_
    refine Continuous.mul (continuous_finset_prod _ fun a _ => ?_)
      (continuous_finset_prod _ fun b _ => ?_)
    · exact continuous_subtype_val.matrix_elem _ _
    · exact (continuous_subtype_val.matrix_elem _ _).star
  have hint : Integrable (fun V : U d => tensorMoment t (V : Matrix (Fin d) (Fin d) ℂ)) ν :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : Matrix (MIdx d t) (MIdx d t) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ p q)
  have := ContinuousLinearMap.integral_comp_comm L hint
  simpa [L, momentOp] using this

lemma integral_born_pow {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian)
    (ν : Measure (U d)) [IsFiniteMeasure ν] (x : Fin d) (k : ℕ) :
    ∫ V, bornProb ρ V x ^ k ∂ν = (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d,
      (∏ j, ρ (a j) (b j)) * momentOp ν k (fun _ => x, fun _ => x) (a, b)).re := by
  simp_rw [born_pow_eq ρ hρ _ x k]
  have hcont : ∀ a b : Fin k → Fin d, Continuous (fun V : U d =>
      (∏ j, ρ (a j) (b j)) *
        tensorMoment k (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b)) := by
    intro a b
    refine continuous_const.mul ?_
    unfold tensorMoment
    refine Continuous.mul (continuous_finset_prod _ fun a _ => ?_)
      (continuous_finset_prod _ fun b _ => ?_)
    · exact continuous_subtype_val.matrix_elem _ _
    · exact (continuous_subtype_val.matrix_elem _ _).star
  have hint : ∀ a b : Fin k → Fin d, Integrable (fun V : U d =>
      (∏ j, ρ (a j) (b j)) *
        tensorMoment k (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b)) ν :=
    fun a b => (hcont a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_re (integrable_finset_sum _ fun a _ =>
    integrable_finset_sum _ fun b _ => hint a b)).trans ?_
  show Complex.re _ = Complex.re _
  congr 1
  rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_finset_sum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_const_mul, integral_tensorMoment_entry]

lemma design_born_pow {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian)
    (μH ν : Measure (U d)) (k : ℕ) (hH : IsHaarProb μH) (hν : IsExactDesign μH ν k) (x : Fin d) :
    ∫ V, bornProb ρ V x ^ k ∂ν = ∫ V, bornProb ρ V x ^ k ∂μH := by
  haveI := hν.1; haveI := hH.1
  rw [integral_born_pow ρ hρ ν x k, integral_born_pow ρ hρ μH x k, hν.2]

lemma bornProb_nonneg {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (V : U d)
    (x : Fin d) : 0 ≤ bornProb ρ V x := by
  unfold bornProb
  have hpsd : ((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
    rw [Matrix.star_eq_conjTranspose]; exact hρ.1.mul_mul_conjTranspose_same _
  have := hpsd.diag_nonneg (i := x)
  exact (Complex.le_def.mp this).1

lemma sum_bornProb {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (V : U d) :
    ∑ x, bornProb ρ V x = 1 := by
  unfold bornProb
  rw [← Complex.re_sum]
  have hVV : star (V : Matrix (Fin d) (Fin d) ℂ) * (V : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.2
  have : ∑ x, ((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)) x x =
      ρ.trace := by
    change Matrix.trace _ = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  rw [this, hρ.2]; simp

lemma continuous_bornProb {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (x : Fin d) :
    Continuous (fun V : U d => bornProb ρ V x) := by
  unfold bornProb
  exact Complex.continuous_re.comp
    (((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val.star).matrix_elem _ _)

lemma expect_setting_snd {d NM : ℕ} (ν : Measure (U d)) [IsFiniteMeasure ν]
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (f : (Fin NM → Fin d) → ℝ) :
    expect (cbneSetting ν ρ NM) (fun x => f x.2) =
      ∫ V, ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f b ∂ν := by
  have hcontP : ∀ b : Fin NM → Fin d, Continuous (fun V : U d => ∏ i, bornProb ρ V (b i)) :=
    fun b => continuous_finset_prod _ fun i _ => continuous_bornProb ρ (b i)
  have hintP : ∀ b : Fin NM → Fin d, Integrable (fun V : U d => ∏ i, bornProb ρ V (b i)) ν :=
    fun b => (hcontP b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : ∀ (b : Fin NM → Fin d) (V : U d), 0 ≤ ∏ i, bornProb ρ V (b i) :=
    fun b V => Finset.prod_nonneg fun i _ => bornProb_nonneg ρ hρ V (b i)
  haveI : ∀ b : Fin NM → Fin d,
      IsFiniteMeasure (ν.withDensity fun V => ENNReal.ofReal (∏ i, bornProb ρ V (b i))) :=
    fun b => isFiniteMeasure_withDensity_ofReal (hintP b).2
  have hmeas : Measurable (fun x : U d × (Fin NM → Fin d) => f x.2) :=
    (measurable_of_finite f).comp measurable_snd
  unfold expect cbneSetting settingLaw
  rw [integral_finsetSum_measure]
  · rw [integral_finset_sum _ (fun b _ => (hintP b).mul_const _)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_map (show Measurable (fun V : U d => (V, b)) from
      measurable_id.prodMk measurable_const).aemeasurable hmeas.aestronglyMeasurable]
    dsimp only
    rw [integral_const, integral_mul_const, smul_eq_mul]
    congr 1
    rw [Measure.real, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hintP b) (Filter.Eventually.of_forall (hnn b)),
      ENNReal.toReal_ofReal (integral_nonneg (hnn b))]
  · intro b _
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ c, |f c|)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun c => |f c|) (fun c _ => abs_nonneg _) (Finset.mem_univ x.2)

lemma indicator_allEqual {d NM : ℕ} (S : Finset (Fin NM)) (hS : S.Nonempty)
    (b : Fin NM → Fin d) :
    (if AllEqualOn b S then (1:ℝ) else 0) = ∑ x : Fin d, ∏ i ∈ S, (if b i = x then (1:ℝ) else 0) := by
  simp_rw [Finset.prod_boole]
  by_cases h : AllEqualOn b S
  · obtain ⟨i0, hi0⟩ := hS
    have hx : ∀ x, (∀ i ∈ S, b i = x) ↔ x = b i0 :=
      fun x => ⟨fun hx => (hx i0 hi0).symm, fun hx i hi => hx ▸ h i hi i0 hi0⟩
    simp_rw [hx]
    simp [h]
  · have hx : ∀ x, ¬ (∀ i ∈ S, b i = x) :=
      fun x hx => h (fun i hi j hj => (hx i hi).trans (hx j hj).symm)
    simp [hx, h]

lemma sum_prod_allEqual {d NM : ℕ} (P : Fin d → ℝ) (hP : ∑ y, P y = 1) (S : Finset (Fin NM))
    (hS : S.Nonempty) :
    ∑ b : Fin NM → Fin d, (∏ i, P (b i)) * (if AllEqualOn b S then (1:ℝ) else 0) =
      ∑ x, P x ^ S.card := by
  simp_rw [indicator_allEqual S hS, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h1 : ∀ b : Fin NM → Fin d, (∏ i, P (b i)) * ∏ i ∈ S, (if b i = x then (1:ℝ) else 0) =
      ∏ i, (P (b i) * (if i ∈ S then (if b i = x then (1:ℝ) else 0) else 1)) := by
    intro b
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i y => P y * (if i ∈ S then (if y = x then (1:ℝ) else 0) else 1))]
  have h2 : ∀ i, ∑ y, P y * (if i ∈ S then (if y = x then (1:ℝ) else 0) else 1) =
      if i ∈ S then P x else 1 := by
    intro i
    split_ifs with hi
    · simp
    · simp [hP]
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

end S1Aux

namespace S1Aux

lemma expect_Mhat_eq (n k NM : ℕ) (hk : 1 ≤ k) (hkNM : k ≤ NM)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : IsDensity ρ) (ν : Measure (U (2 ^ n)))
    [IsFiniteMeasure ν] :
    expect (cbneSetting ν ρ NM) (fun x => Mhat k x.2) =
      kappa (2 ^ n) k / ((2 ^ n : ℕ) : ℝ) * ∑ x, ∫ V, bornProb ρ V x ^ k ∂ν := by
  have hd : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hC : (0 : ℝ) < (NM.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkNM
  rw [S1Aux.expect_setting_snd ν ρ hρ (fun b => Mhat (d := 2 ^ n) k b)]
  have hpt : ∀ V : U (2 ^ n), ∑ b : Fin NM → Fin (2 ^ n),
      (∏ i, bornProb ρ V (b i)) * Mhat (d := 2 ^ n) k b =
      kappa (2 ^ n) k / ((2 ^ n : ℕ) : ℝ) * ∑ x, bornProb ρ V x ^ k := by
    intro V
    have hS : ∀ S ∈ kSubsets NM k, ∑ b : Fin NM → Fin (2 ^ n),
        (∏ i, bornProb ρ V (b i)) * (if AllEqualOn b S then (1:ℝ) else 0) =
          ∑ x, bornProb ρ V x ^ k := by
      intro S hS
      have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rw [S1Aux.sum_prod_allEqual _ (S1Aux.sum_bornProb ρ hρ V) S hne, hcard]
    unfold Mhat
    simp only [Finset.natCast_card_filter]
    have h1 : ∀ b : Fin NM → Fin (2 ^ n), (∏ i, bornProb ρ V (b i)) *
        (kappa (2 ^ n) k / (((2 ^ n : ℕ) : ℝ) * (NM.choose k : ℝ)) *
          ∑ S ∈ kSubsets NM k, (if AllEqualOn b S then (1:ℝ) else 0)) =
        kappa (2 ^ n) k / (((2 ^ n : ℕ) : ℝ) * (NM.choose k : ℝ)) *
          ∑ S ∈ kSubsets NM k, (∏ i, bornProb ρ V (b i)) * (if AllEqualOn b S then (1:ℝ) else 0) := by
      intro b
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S _ => by ring)
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl hS, Finset.sum_const, kSubsets,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, integral_finset_sum _ (fun x _ =>
    (show Continuous (fun V : U (2 ^ n) => bornProb ρ V x ^ k) from
      (S1Aux.continuous_bornProb ρ x).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]

/-- A PSD factorization `A = Bᴴ B`. -/
lemma psd_factor {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    ∃ B : Matrix ι ι ℂ, A = Bᴴ * B := by
  set U : Matrix ι ι ℂ := (hA.1.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  refine ⟨Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ)) * star U, ?_⟩
  conv_lhs => rw [hA.1.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [show (Matrix.diagonal (star fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ))) =
      Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ)) by
    congr 1; funext i; simp]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  congr 3
  funext i
  simp only [Function.comp_apply]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  rfl

end S1Aux

namespace S1Aux

lemma psd_pair_nonneg {d k : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef)
    (X : Matrix ((Fin k → Fin d) × (Fin k → Fin d)) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ)
    (hX : X.PosSemidef) (c : Fin k → Fin d) :
    0 ≤ (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, ρ (a j) (b j)) * X (a, c) (b, c)).re := by
  obtain ⟨B, hB⟩ := psd_factor ρ hρ
  set v : (Fin k → Fin d) → (Fin k → Fin d) → ℂ := fun m a => ∏ j, B (m j) (a j) with hv
  have hR : ∀ a b : Fin k → Fin d, (∏ j, ρ (a j) (b j)) =
      ∑ m : Fin k → Fin d, (starRingEnd ℂ) (v m a) * v m b := by
    intro a b
    have : ∀ j, ρ (a j) (b j) = ∑ l, (starRingEnd ℂ) (B l (a j)) * B l (b j) := by
      intro j; rw [hB, Matrix.mul_apply]; simp [Matrix.conjTranspose_apply]
    simp_rw [this]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hv]; dsimp only
    rw [map_prod, ← Finset.prod_mul_distrib]
  have hY := hX.submatrix (fun a : Fin k → Fin d => (a, c))
  have hterm : ∀ m : Fin k → Fin d,
      star (v m) ⬝ᵥ ((X.submatrix (fun a : Fin k → Fin d => (a, c)) (fun a => (a, c))) *ᵥ v m) =
        ∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d,
          (starRingEnd ℂ) (v m a) * v m b * X (a, c) (b, c) := by
    intro m
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp only [Complex.star_def]
    ring
  have hsum : (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, ρ (a j) (b j)) * X (a, c) (b, c)) =
      ∑ m : Fin k → Fin d,
        star (v m) ⬝ᵥ ((X.submatrix (fun a : Fin k → Fin d => (a, c)) (fun a => (a, c))) *ᵥ v m) := by
    simp_rw [hterm, hR, Finset.sum_mul]
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hsum]
  have : 0 ≤ ∑ m : Fin k → Fin d,
      star (v m) ⬝ᵥ ((X.submatrix (fun a : Fin k → Fin d => (a, c)) (fun a => (a, c))) *ᵥ v m) :=
    Finset.sum_nonneg (fun m _ => hY.dotProduct_mulVec_nonneg (v m))
  exact (Complex.le_def.mp this).1

/-- Under a `μ`-approximate design, the single-row moment is within the factor `1 ± μ` of Haar. -/
lemma approx_born_pow {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef)
    (μH ν : Measure (U d)) (k : ℕ) (mu : ℝ) (hH : IsHaarProb μH)
    (hν : IsApproxDesign μH ν k mu) (x : Fin d) :
    (1 - mu) * ∫ V, bornProb ρ V x ^ k ∂μH ≤ ∫ V, bornProb ρ V x ^ k ∂ν ∧
      ∫ V, bornProb ρ V x ^ k ∂ν ≤ (1 + mu) * ∫ V, bornProb ρ V x ^ k ∂μH := by
  haveI := hν.1; haveI := hH.1
  rw [integral_born_pow ρ hρ.1 ν x k, integral_born_pow ρ hρ.1 μH x k]
  have h1 := psd_pair_nonneg ρ hρ _ hν.2.1 (fun _ => x)
  have h2 := psd_pair_nonneg ρ hρ _ hν.2.2 (fun _ => x)
  simp only [Matrix.sub_apply, Matrix.smul_apply, choiTwirl, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Complex.sub_re] at h1 h2
  have e1 : (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, ρ (a j) (b j)) *
      (((1 - mu : ℝ) : ℂ) * momentOp μH k (fun _ => x, fun _ => x) (a, b))).re =
      (1 - mu) * (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, ρ (a j) (b j)) *
        momentOp μH k (fun _ => x, fun _ => x) (a, b)).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  have e2 : (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, ρ (a j) (b j)) *
      (((1 + mu : ℝ) : ℂ) * momentOp μH k (fun _ => x, fun _ => x) (a, b))).re =
      (1 + mu) * (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, ρ (a j) (b j)) *
        momentOp μH k (fun _ => x, fun _ => x) (a, b)).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  rw [e1] at h1
  rw [e2] at h2
  constructor <;> linarith

end S1Aux

namespace S1Aux

lemma bornProb_add_smul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) (V : U d) (x : Fin d) :
    bornProb (A + (c : ℂ) • B) V x = bornProb A V x + c * bornProb B V x := by
  unfold bornProb
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]

lemma bornProb_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) (V : U d) (x : Fin d) :
    bornProb ((c : ℂ) • A) V x = c * bornProb A V x := by
  unfold bornProb
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]

lemma permTrace_smul {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (π : Equiv.Perm (Fin m)) :
    permTrace (fun _ => c • A) π = c ^ m * permTrace (fun _ => A) π := by
  rw [S3Aux.permTrace_eq_pt, S3Aux.permTrace_eq_pt]
  unfold S3Aux.pt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma trace_re_nonneg {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (hO : O.PosSemidef) :
    0 ≤ O.trace.re := (Complex.le_def.mp hO.trace_nonneg).1

lemma trace_ofReal {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (hO : O.IsHermitian) :
    ((O.trace.re : ℝ) : ℂ) = O.trace := by
  have h2 : star O.trace = O.trace := by rw [← Matrix.trace_conjTranspose, hO.eq]
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h2
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

lemma sigma_density {d : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (hO : O.PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    IsDensity ((((1 + t * O.trace.re)⁻¹ : ℝ) : ℂ) • (ρ + (t : ℂ) • O)) := by
  have hτ := trace_re_nonneg O hO
  have hpos : 0 < 1 + t * O.trace.re := by positivity
  constructor
  · refine Matrix.PosSemidef.smul (hρ.1.add (hO.smul ?_)) ?_
    · exact Complex.zero_le_real.mpr ht
    · exact Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le)
  · rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, hρ.2, ← trace_ofReal O hO.1,
      smul_eq_mul, smul_eq_mul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      Complex.ofReal_re, inv_mul_cancel₀ hpos.ne']

lemma haar_mixed_t {d : ℕ} (m : ℕ) (ρ O : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (hO : O.PosSemidef) (μH : Measure (U d)) (hH : IsHaarProb μH) (x : Fin d) (t : ℝ)
    (ht : 0 ≤ t) :
    ∫ V, (bornProb ρ V x + t * bornProb O V x) ^ m ∂μH =
      ((m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m),
        permTrace (fun _ => ρ + (t : ℂ) • O) π).re / kappa d m := by
  have hd : 0 < d := Fin.pos x
  have hτ := trace_re_nonneg O hO
  have hpos : 0 < 1 + t * O.trace.re := by positivity
  have hκ := kappa_pos d m hd
  have h := haar_born d m _ (sigma_density ρ O hρ hO t ht) μH hH x
  simp_rw [bornProb_smul, bornProb_add_smul, mul_pow] at h
  rw [integral_const_mul] at h
  unfold zeta at h
  simp_rw [permTrace_smul] at h
  rw [← Finset.mul_sum, ← Complex.ofReal_pow, mul_left_comm, Complex.re_ofReal_mul] at h
  have hc : (0 : ℝ) < ((1 + t * O.trace.re)⁻¹) ^ m := by positivity
  rw [mul_div_assoc] at h
  exact mul_left_cancel₀ hc.ne' h

end S1Aux
namespace S1Aux

lemma hasDerivAt_LHS {d : ℕ} (m : ℕ) (hm : 1 ≤ m) (ρ O : Matrix (Fin d) (Fin d) ℂ)
    (μH : Measure (U d)) [IsFiniteMeasure μH] (x : Fin d) :
    HasDerivAt (fun t : ℝ => ∫ V, (bornProb ρ V x + t * bornProb O V x) ^ m ∂μH)
      ((m : ℝ) * ∫ V, bornProb O V x * bornProb ρ V x ^ (m - 1) ∂μH) 0 := by
  have hcont : ∀ i : ℕ, Continuous (fun V : U d =>
      bornProb O V x ^ i * bornProb ρ V x ^ (m - i) * (m.choose i : ℝ)) := fun i =>
    (((continuous_bornProb O x).pow i).mul ((continuous_bornProb ρ x).pow (m - i))).mul
      continuous_const
  have hint : ∀ i : ℕ, Integrable (fun V : U d =>
      bornProb O V x ^ i * bornProb ρ V x ^ (m - i) * (m.choose i : ℝ)) μH := fun i =>
    (hcont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfun : (fun t : ℝ => ∫ V, (bornProb ρ V x + t * bornProb O V x) ^ m ∂μH) =
      fun t => ∑ i ∈ Finset.range (m + 1), t ^ i *
        ∫ V, bornProb O V x ^ i * bornProb ρ V x ^ (m - i) * (m.choose i : ℝ) ∂μH := by
    funext t
    have : ∀ V : U d, (bornProb ρ V x + t * bornProb O V x) ^ m =
        ∑ i ∈ Finset.range (m + 1), t ^ i *
          (bornProb O V x ^ i * bornProb ρ V x ^ (m - i) * (m.choose i : ℝ)) := by
      intro V
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    simp_rw [this]
    rw [integral_finset_sum _ (fun i _ => (hint i).const_mul _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul]
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.range (m + 1), t ^ i *
        ∫ V, bornProb O V x ^ i * bornProb ρ V x ^ (m - i) * (m.choose i : ℝ) ∂μH)
      (∑ i ∈ Finset.range (m + 1), ((i : ℝ) * (0 : ℝ) ^ (i - 1)) *
        ∫ V, bornProb O V x ^ i * bornProb ρ V x ^ (m - i) * (m.choose i : ℝ) ∂μH) 0 := by
    exact HasDerivAt.fun_sum (u := Finset.range (m + 1)) (fun i _ =>
      (hasDerivAt_pow i (0 : ℝ)).mul_const
        (∫ V, bornProb O V x ^ i * bornProb ρ V x ^ (m - i) * (m.choose i : ℝ) ∂μH))
  convert hd using 1
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul, pow_one, Nat.choose_one_right]
    rw [← integral_const_mul]
    congr 1
    funext V
    ring
  · intro i _ hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · have : i = 0 := by omega
      subst this; simp
    · have : (0 : ℝ) ^ (i - 1) = 0 := zero_pow (by omega)
      rw [this]; simp
  · intro h; simp at h; omega

lemma hasDerivAt_affine_prod {m : ℕ} (a b : Fin m → ℂ) :
    HasDerivAt (fun t : ℝ => ∏ l, (a l + (t : ℂ) * b l))
      (∑ l, (∏ l' ∈ Finset.univ.erase l, a l') * b l) 0 := by
  have hf : ∀ l ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun t : ℝ => a l + (t : ℂ) * b l) (b l) 0 := by
    intro l _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    simpa using (h1.mul_const (b l)).const_add (a l)
  have := HasDerivAt.fun_finsetProd hf
  simpa [smul_eq_mul] using this

end S1Aux
namespace S1Aux

lemma pt_update_sum {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (ρ O : Matrix ι ι ℂ)
    (π : Equiv.Perm (Fin m)) :
    ∑ j : Fin m, S3Aux.pt (Function.update (fun _ => ρ) j O) π =
      ∑ i : Fin m → ι, ∑ l : Fin m,
        (∏ l' ∈ Finset.univ.erase l, ρ (i (π l')) (i l')) * O (i (π l)) (i l) := by
  unfold S3Aux.pt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl (fun l' hl' => ?_)
  have hne : π l' ≠ π l := fun h => (Finset.ne_of_mem_erase hl') (π.injective h)
  rw [Function.update_of_ne hne]

lemma pt_comp_conj {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (A : Fin m → Matrix ι ι ℂ)
    (g π : Equiv.Perm (Fin m)) :
    S3Aux.pt (A ∘ g) (g⁻¹ * π * g) = S3Aux.pt A π := by
  unfold S3Aux.pt
  let e : (Fin m → ι) ≃ (Fin m → ι) :=
    { toFun := fun i => i ∘ g
      invFun := fun i => i ∘ g.symm
      left_inv := fun i => by funext x; simp
      right_inv := fun i => by funext x; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have := Equiv.prod_comp g (fun l => A (π l) (i (π l)) (i l))
  simp only [e, Equiv.coe_fn_mk, Function.comp_apply, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this ⊢
  exact this

lemma rhoThenObs_eq_comp {ι : Type} {k : ℕ} (ρ O : Matrix ι ι ℂ) (j : Fin (k + 1)) :
    rhoThenObs (k := k) ρ O =
      (Function.update (fun _ => ρ) j O) ∘ (Equiv.swap j (Fin.last k)) := by
  funext l
  simp only [rhoThenObs, Function.comp_apply]
  by_cases hl : l = Fin.last k
  · subst hl
    rw [Equiv.swap_apply_right, Function.update_self]
    simp
  · have hlt : (l : ℕ) < k := by
      have := l.isLt
      have h2 : (l : ℕ) ≠ k := fun h => hl (Fin.ext (by simp [h]))
      omega
    rw [if_pos hlt]
    by_cases hj : l = j
    · subst hj
      rw [Equiv.swap_apply_left, Function.update_of_ne (fun h => hl h.symm)]
    · rw [Equiv.swap_apply_of_ne_of_ne hj hl, Function.update_of_ne hj]

lemma sum_pt_update {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (ρ O : Matrix ι ι ℂ)
    (j : Fin (k + 1)) :
    ∑ π : Equiv.Perm (Fin (k + 1)), S3Aux.pt (Function.update (fun _ => ρ) j O) π =
      ∑ π : Equiv.Perm (Fin (k + 1)), S3Aux.pt (rhoThenObs (k := k) ρ O) π := by
  rw [rhoThenObs_eq_comp ρ O j]
  have key : ∀ π : Equiv.Perm (Fin (k + 1)),
      S3Aux.pt ((Function.update (fun _ => ρ) j O) ∘ (Equiv.swap j (Fin.last k))) π =
        S3Aux.pt (Function.update (fun _ => ρ) j O)
          (Equiv.swap j (Fin.last k) * π * (Equiv.swap j (Fin.last k))⁻¹) := by
    intro π
    have := pt_comp_conj (Function.update (fun _ => ρ) j O) (Equiv.swap j (Fin.last k))
      (Equiv.swap j (Fin.last k) * π * (Equiv.swap j (Fin.last k))⁻¹)
    rwa [show (Equiv.swap j (Fin.last k))⁻¹ * (Equiv.swap j (Fin.last k) * π *
      (Equiv.swap j (Fin.last k))⁻¹) * (Equiv.swap j (Fin.last k)) = π by group] at this
  simp_rw [key]
  exact (Equiv.sum_comp (MulAut.conj (Equiv.swap j (Fin.last k))).toEquiv
    (fun π => S3Aux.pt (Function.update (fun _ => ρ) j O) π)).symm

lemma hasDerivAt_RHS {d m : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) :
    HasDerivAt (fun t : ℝ => ((m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m),
        permTrace (fun _ => ρ + (t : ℂ) • O) π).re)
      (((m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m), ∑ j : Fin m,
        S3Aux.pt (Function.update (fun _ => ρ) j O) π).re) 0 := by
  have h1 : ∀ (t : ℝ) (π : Equiv.Perm (Fin m)), permTrace (fun _ => ρ + (t : ℂ) • O) π =
      ∑ i : Fin m → Fin d, ∏ l, (ρ (i (π l)) (i l) + (t : ℂ) * O (i (π l)) (i l)) := by
    intro t π
    rw [S3Aux.permTrace_eq_pt]
    unfold S3Aux.pt
    simp [Matrix.add_apply, Matrix.smul_apply]
  have hfun : (fun t : ℝ => ((m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m),
        permTrace (fun _ => ρ + (t : ℂ) • O) π)) =
      fun t : ℝ => (m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m),
        ∑ i : Fin m → Fin d, ∏ l, (ρ (i (π l)) (i l) + (t : ℂ) * O (i (π l)) (i l)) := by
    funext t; simp_rw [h1]
  have hd : HasDerivAt (fun t : ℝ => (m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m),
        ∑ i : Fin m → Fin d, ∏ l, (ρ (i (π l)) (i l) + (t : ℂ) * O (i (π l)) (i l)))
      ((m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m), ∑ i : Fin m → Fin d,
        ∑ l, (∏ l' ∈ Finset.univ.erase l, ρ (i (π l')) (i l')) * O (i (π l)) (i l)) 0 :=
    (HasDerivAt.fun_sum fun π _ => HasDerivAt.fun_sum fun i _ =>
      hasDerivAt_affine_prod _ _).const_mul _
  rw [← hfun] at hd
  simp_rw [← pt_update_sum] at hd
  have h2 := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hd
  simpa only [Function.comp_def, Complex.reCLM_apply] using h2

lemma haar_mixed {d k : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (hO : O.PosSemidef) (μH : Measure (U d)) (hH : IsHaarProb μH) (x : Fin d) :
    ∫ V, bornProb O V x * bornProb ρ V x ^ k ∂μH = xi ρ O k / kappa d (k + 1) := by
  have hd : 0 < d := Fin.pos x
  have hκ := kappa_pos d (k + 1) hd
  haveI := hH.1
  have hL := hasDerivAt_LHS (k + 1) (by omega) ρ O μH x
  have hR := (hasDerivAt_RHS (m := k + 1) ρ O).div_const (kappa d (k + 1))
  have h1 : HasDerivWithinAt (fun t : ℝ => ∫ V, (bornProb ρ V x + t * bornProb O V x) ^ (k + 1) ∂μH)
      ((((k + 1).factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin (k + 1)), ∑ j : Fin (k + 1),
        S3Aux.pt (Function.update (fun _ => ρ) j O) π).re / kappa d (k + 1)) (Set.Ici 0) 0 := by
    refine hR.hasDerivWithinAt.congr (fun t ht => ?_) ?_
    · exact haar_mixed_t (k + 1) ρ O hρ hO μH hH x t ht
    · exact haar_mixed_t (k + 1) ρ O hρ hO μH hH x 0 le_rfl
  have heq := (uniqueDiffOn_Ici (0 : ℝ) 0 (Set.mem_Ici.mpr le_rfl)).eq_deriv _ hL.hasDerivWithinAt h1
  have hsym : ∑ π : Equiv.Perm (Fin (k + 1)), ∑ j : Fin (k + 1),
      S3Aux.pt (Function.update (fun _ => ρ) j O) π =
      ((k + 1 : ℕ) : ℂ) * ∑ π : Equiv.Perm (Fin (k + 1)), permTrace (rhoThenObs (k := k) ρ O) π := by
    rw [Finset.sum_comm]
    simp_rw [sum_pt_update ρ O, S3Aux.permTrace_eq_pt]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsym, mul_left_comm, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at heq
  have hxi : xi ρ O k = (((k + 1).factorial : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (k + 1)), permTrace (rhoThenObs (k := k) ρ O) π).re := rfl
  rw [← hxi] at heq
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel] at heq
  have : ∫ V, bornProb O V x * bornProb ρ V x ^ k ∂μH = xi ρ O k / kappa d (k + 1) := by
    have h2 : ((k + 1 : ℕ) : ℝ) * ∫ V, bornProb O V x * bornProb ρ V x ^ k ∂μH =
        ((k + 1 : ℕ) : ℝ) * (xi ρ O k / kappa d (k + 1)) := by
      rw [mul_div_assoc] at heq
      exact_mod_cast heq
    exact mul_left_cancel₀ hk1 h2
  exact this

end S1Aux
namespace S1Aux

lemma born_prod_eq {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ j, (A j).IsHermitian) (V : U d) (x : Fin d) :
    ∏ j, bornProb (A j) V x = (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d,
      (∏ j, A j (a j) (b j)) *
        tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b)).re := by
  have h0 : ((∏ j, bornProb (A j) V x : ℝ) : ℂ) =
      ∏ j, ((V : Matrix (Fin d) (Fin d) ℂ) * A j * star (V : Matrix (Fin d) (Fin d) ℂ)) x x := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl (fun j _ => born_ofReal (A j) (hA j) V x)
  have h1 : ∏ j, ((V : Matrix (Fin d) (Fin d) ℂ) * A j * star (V : Matrix (Fin d) (Fin d) ℂ)) x x =
      ∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d,
        (∏ j, A j (a j) (b j)) *
          tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b) := by
    have hz : ∀ j, ((V : Matrix (Fin d) (Fin d) ℂ) * A j * star (V : Matrix (Fin d) (Fin d) ℂ)) x x =
        ∑ l, ∑ m', (V : Matrix (Fin d) (Fin d) ℂ) x l * A j l m' *
          star ((V : Matrix (Fin d) (Fin d) ℂ) x m') := by
      intro j
      simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hz]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold tensorMoment
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  calc ∏ j, bornProb (A j) V x = (((∏ j, bornProb (A j) V x : ℝ) : ℂ)).re :=
        (Complex.ofReal_re _).symm
    _ = _ := by rw [h0, h1]

lemma integral_born_prod {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ j, (A j).IsHermitian) (ν : Measure (U d)) [IsFiniteMeasure ν] (x : Fin d) :
    ∫ V, ∏ j, bornProb (A j) V x ∂ν = (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d,
      (∏ j, A j (a j) (b j)) * momentOp ν m (fun _ => x, fun _ => x) (a, b)).re := by
  simp_rw [born_prod_eq A hA _ x]
  have hcont : ∀ a b : Fin m → Fin d, Continuous (fun V : U d =>
      (∏ j, A j (a j) (b j)) *
        tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b)) := by
    intro a b
    refine continuous_const.mul ?_
    unfold tensorMoment
    refine Continuous.mul (continuous_finset_prod _ fun a _ => ?_)
      (continuous_finset_prod _ fun b _ => ?_)
    · exact continuous_subtype_val.matrix_elem _ _
    · exact (continuous_subtype_val.matrix_elem _ _).star
  have hint : ∀ a b : Fin m → Fin d, Integrable (fun V : U d =>
      (∏ j, A j (a j) (b j)) *
        tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b)) ν :=
    fun a b => (hcont a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_re (integrable_finset_sum _ fun a _ =>
    integrable_finset_sum _ fun b _ => hint a b)).trans ?_
  show Complex.re _ = Complex.re _
  congr 1
  rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_finset_sum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_const_mul, integral_tensorMoment_entry]

lemma psd_pair_nonneg' {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ j, (A j).PosSemidef)
    (X : Matrix ((Fin k → Fin d) × (Fin k → Fin d)) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ)
    (hX : X.PosSemidef) (c : Fin k → Fin d) :
    0 ≤ (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, A j (a j) (b j)) * X (a, c) (b, c)).re := by
  choose B hB using fun j => psd_factor (A j) (hA j)
  set v : (Fin k → Fin d) → (Fin k → Fin d) → ℂ := fun m a => ∏ j, B j (m j) (a j) with hv
  have hR : ∀ a b : Fin k → Fin d, (∏ j, A j (a j) (b j)) =
      ∑ m : Fin k → Fin d, (starRingEnd ℂ) (v m a) * v m b := by
    intro a b
    have : ∀ j, A j (a j) (b j) = ∑ l, (starRingEnd ℂ) (B j l (a j)) * B j l (b j) := by
      intro j; rw [hB j, Matrix.mul_apply]; simp [Matrix.conjTranspose_apply]
    simp_rw [this]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hv]; dsimp only
    rw [map_prod, ← Finset.prod_mul_distrib]
  have hY := hX.submatrix (fun a : Fin k → Fin d => (a, c))
  have hterm : ∀ m : Fin k → Fin d,
      star (v m) ⬝ᵥ ((X.submatrix (fun a : Fin k → Fin d => (a, c)) (fun a => (a, c))) *ᵥ v m) =
        ∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d,
          (starRingEnd ℂ) (v m a) * v m b * X (a, c) (b, c) := by
    intro m
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp only [Complex.star_def]
    ring
  have hsum : (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, A j (a j) (b j)) * X (a, c) (b, c)) =
      ∑ m : Fin k → Fin d,
        star (v m) ⬝ᵥ ((X.submatrix (fun a : Fin k → Fin d => (a, c)) (fun a => (a, c))) *ᵥ v m) := by
    simp_rw [hterm, hR, Finset.sum_mul]
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hsum]
  have : 0 ≤ ∑ m : Fin k → Fin d,
      star (v m) ⬝ᵥ ((X.submatrix (fun a : Fin k → Fin d => (a, c)) (fun a => (a, c))) *ᵥ v m) :=
    Finset.sum_nonneg (fun m _ => hY.dotProduct_mulVec_nonneg (v m))
  exact (Complex.le_def.mp this).1

lemma approx_born_prod {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ j, (A j).PosSemidef)
    (μH ν : Measure (U d)) (mu : ℝ) (hH : IsHaarProb μH)
    (hν : IsApproxDesign μH ν m mu) (x : Fin d) :
    (1 - mu) * ∫ V, ∏ j, bornProb (A j) V x ∂μH ≤ ∫ V, ∏ j, bornProb (A j) V x ∂ν ∧
      ∫ V, ∏ j, bornProb (A j) V x ∂ν ≤ (1 + mu) * ∫ V, ∏ j, bornProb (A j) V x ∂μH := by
  haveI := hν.1; haveI := hH.1
  have hAH : ∀ j, (A j).IsHermitian := fun j => (hA j).1
  rw [integral_born_prod A hAH ν x, integral_born_prod A hAH μH x]
  have h1 := psd_pair_nonneg' A hA _ hν.2.1 (fun _ => x)
  have h2 := psd_pair_nonneg' A hA _ hν.2.2 (fun _ => x)
  simp only [Matrix.sub_apply, Matrix.smul_apply, choiTwirl, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Complex.sub_re] at h1 h2
  have e1 : (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d, (∏ j, A j (a j) (b j)) *
      (((1 - mu : ℝ) : ℂ) * momentOp μH m (fun _ => x, fun _ => x) (a, b))).re =
      (1 - mu) * (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d, (∏ j, A j (a j) (b j)) *
        momentOp μH m (fun _ => x, fun _ => x) (a, b)).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  have e2 : (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d, (∏ j, A j (a j) (b j)) *
      (((1 + mu : ℝ) : ℂ) * momentOp μH m (fun _ => x, fun _ => x) (a, b))).re =
      (1 + mu) * (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d, (∏ j, A j (a j) (b j)) *
        momentOp μH m (fun _ => x, fun _ => x) (a, b)).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  rw [e1] at h1
  rw [e2] at h2
  constructor <;> linarith

lemma prod_rhoThenObs {d k : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) (V : U d) (x : Fin d) :
    ∏ j : Fin (k + 1), bornProb (rhoThenObs (k := k) ρ O j) V x =
      bornProb O V x * bornProb ρ V x ^ k := by
  rw [Fin.prod_univ_castSucc]
  have h1 : ∀ j : Fin k, rhoThenObs (k := k) ρ O (Fin.castSucc j) = ρ := by
    intro j; simp [rhoThenObs]
  have h2 : rhoThenObs (k := k) ρ O (Fin.last k) = O := by simp [rhoThenObs]
  simp only [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

lemma sum_prod_const {d NM : ℕ} (P : Fin d → ℝ) (hP : ∑ y, P y = 1) (S : Finset (Fin NM))
    (x : Fin d) :
    ∑ b : Fin NM → Fin d, (∏ i, P (b i)) * (if ∀ i ∈ S, b i = x then (1:ℝ) else 0) =
      P x ^ S.card := by
  have h0 : ∀ b : Fin NM → Fin d, (if ∀ i ∈ S, b i = x then (1:ℝ) else 0) =
      ∏ i ∈ S, (if b i = x then (1:ℝ) else 0) := by
    intro b
    rw [Finset.prod_boole]
    by_cases h : ∀ i ∈ S, b i = x
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  simp_rw [h0]
  have h1 : ∀ b : Fin NM → Fin d, (∏ i, P (b i)) * ∏ i ∈ S, (if b i = x then (1:ℝ) else 0) =
      ∏ i, (P (b i) * (if i ∈ S then (if b i = x then (1:ℝ) else 0) else 1)) := by
    intro b
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i y => P y * (if i ∈ S then (if y = x then (1:ℝ) else 0) else 1))]
  have h2 : ∀ i, ∑ y, P y * (if i ∈ S then (if y = x then (1:ℝ) else 0) else 1) =
      if i ∈ S then P x else 1 := by
    intro i
    split_ifs with hi
    · simp
    · simp [hP]
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma expect_setting_gen {d NM : ℕ} (ν : Measure (U d)) [IsFiniteMeasure ν]
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (f : U d → (Fin NM → Fin d) → ℝ)
    (hf : ∀ b, Continuous (fun V => f V b)) :
    expect (cbneSetting ν ρ NM) (fun x => f x.1 x.2) =
      ∫ V, ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b ∂ν := by
  have hcontP : ∀ b : Fin NM → Fin d, Continuous (fun V : U d => ∏ i, bornProb ρ V (b i)) :=
    fun b => continuous_finset_prod _ fun i _ => continuous_bornProb ρ (b i)
  have hintP : ∀ b : Fin NM → Fin d, Integrable (fun V : U d => ∏ i, bornProb ρ V (b i)) ν :=
    fun b => (hcontP b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintF : ∀ b : Fin NM → Fin d,
      Integrable (fun V : U d => (∏ i, bornProb ρ V (b i)) * f V b) ν :=
    fun b => ((hcontP b).mul (hf b)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnn : ∀ (b : Fin NM → Fin d) (V : U d), 0 ≤ ∏ i, bornProb ρ V (b i) :=
    fun b V => Finset.prod_nonneg fun i _ => bornProb_nonneg ρ hρ V (b i)
  haveI : ∀ b : Fin NM → Fin d,
      IsFiniteMeasure (ν.withDensity fun V => ENNReal.ofReal (∏ i, bornProb ρ V (b i))) :=
    fun b => isFiniteMeasure_withDensity_ofReal (hintP b).2
  have hmeas : Measurable (fun x : U d × (Fin NM → Fin d) => f x.1 x.2) :=
    measurable_from_prod_countable_left (fun b => (hf b).measurable)
  have hmeasP : ∀ b : Fin NM → Fin d,
      Measurable (fun V : U d => (∏ i, bornProb ρ V (b i)).toNNReal) :=
    fun b => (hcontP b).measurable.real_toNNReal
  unfold expect cbneSetting settingLaw
  rw [integral_finsetSum_measure]
  · rw [integral_finset_sum _ (fun b _ => hintF b)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_map (show Measurable (fun V : U d => (V, b)) from
      measurable_id.prodMk measurable_const).aemeasurable hmeas.aestronglyMeasurable]
    dsimp only
    have := integral_withDensity_eq_integral_smul (hmeasP b) (fun V => f V b) (μ := ν)
    simp only [ENNReal.ofReal] at this ⊢
    rw [this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hnn b V)]
  · intro b _
    rw [integrable_map_measure hmeas.aestronglyMeasurable (show Measurable (fun V : U d => (V, b))
      from measurable_id.prodMk measurable_const).aemeasurable]
    exact ((hf b).comp continuous_id).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end S1Aux
namespace S1Aux

lemma continuous_Gammahat {d NM : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (k : ℕ)
    (b : Fin NM → Fin d) : Continuous (fun V : U d => Gammahat O k V b) := by
  unfold Gammahat
  refine continuous_const.mul (continuous_finset_sum _ fun S _ =>
    continuous_finset_sum _ fun x _ => ?_)
  split_ifs
  · exact continuous_bornProb O x
  · exact continuous_const

lemma expect_Gammahat_eq (n k NM : ℕ) (hk : 1 ≤ k) (hkNM : k ≤ NM)
    (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : IsDensity ρ) (ν : Measure (U (2 ^ n)))
    [IsFiniteMeasure ν] :
    expect (cbneSetting ν ρ NM) (fun x => Gammahat O k x.1 x.2) =
      kappa (2 ^ n) (k + 1) / ((2 ^ n : ℕ) : ℝ) *
        ∑ x, ∫ V, bornProb O V x * bornProb ρ V x ^ k ∂ν := by
  have hd : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hC : (0 : ℝ) < (NM.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkNM
  rw [expect_setting_gen ν ρ hρ (fun V b => Gammahat O k V b) (continuous_Gammahat O k)]
  have hpt : ∀ V : U (2 ^ n), ∑ b : Fin NM → Fin (2 ^ n),
      (∏ i, bornProb ρ V (b i)) * Gammahat O k V b =
      kappa (2 ^ n) (k + 1) / ((2 ^ n : ℕ) : ℝ) * ∑ x, bornProb O V x * bornProb ρ V x ^ k := by
    intro V
    unfold Gammahat
    have h1 : ∀ b : Fin NM → Fin (2 ^ n), (∏ i, bornProb ρ V (b i)) *
        (kappa (2 ^ n) (k + 1) / (((2 ^ n : ℕ) : ℝ) * (NM.choose k : ℝ)) *
          ∑ S ∈ kSubsets NM k, ∑ x : Fin (2 ^ n), (if ∀ i ∈ S, b i = x then
            (((V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * O *
              star (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) x x).re else 0)) =
        kappa (2 ^ n) (k + 1) / (((2 ^ n : ℕ) : ℝ) * (NM.choose k : ℝ)) *
          ∑ S ∈ kSubsets NM k, ∑ x : Fin (2 ^ n),
            bornProb O V x * ((∏ i, bornProb ρ V (b i)) *
              (if ∀ i ∈ S, b i = x then (1:ℝ) else 0)) := by
      intro b
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun x _ => ?_))
      by_cases h : ∀ i ∈ S, b i = x
      · rw [if_pos h, if_pos h]; unfold bornProb; ring
      · rw [if_neg h, if_neg h]; ring
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hS : ∀ S ∈ kSubsets NM k, ∑ b : Fin NM → Fin (2 ^ n), ∑ x : Fin (2 ^ n),
        bornProb O V x * ((∏ i, bornProb ρ V (b i)) * (if ∀ i ∈ S, b i = x then (1:ℝ) else 0)) =
          ∑ x, bornProb O V x * bornProb ρ V x ^ k := by
      intro S hS
      have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.mul_sum, sum_prod_const _ (sum_bornProb ρ hρ V) S x, hcard]
    rw [Finset.sum_congr rfl hS, Finset.sum_const, kSubsets, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, integral_finset_sum _ (fun x _ =>
    (show Continuous (fun V : U (2 ^ n) => bornProb O V x * bornProb ρ V x ^ k) from
      (continuous_bornProb O x).mul ((continuous_bornProb ρ x).pow k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]

end S1Aux

namespace S1Aux

lemma rhoThenObs_update {ι : Type} {k : ℕ} (ρ O : Matrix ι ι ℂ) :
    rhoThenObs (k := k) ρ O = Function.update (fun _ => ρ) (Fin.last k) O := by
  rw [rhoThenObs_eq_comp ρ O (Fin.last k), Equiv.swap_self, Equiv.coe_refl, Function.comp_id]

lemma pt_update_add {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (A : Fin m → Matrix ι ι ℂ)
    (j : Fin m) (X Y : Matrix ι ι ℂ) (c : ℂ) (π : Equiv.Perm (Fin m)) :
    S3Aux.pt (Function.update A j (X + c • Y)) π =
      S3Aux.pt (Function.update A j X) π + c * S3Aux.pt (Function.update A j Y) π := by
  unfold S3Aux.pt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hsplit : ∀ Z : Matrix ι ι ℂ, ∏ l, Function.update A j Z (π l) (i (π l)) (i l) =
      Z (i j) (i (π.symm j)) * ∏ l ∈ Finset.univ.erase (π.symm j), A (π l) (i (π l)) (i l) := by
    intro Z
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (π.symm j))]
    simp only [Equiv.apply_symm_apply, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl (fun l hl => ?_)
    have hne : π l ≠ j := fun h =>
      (Finset.ne_of_mem_erase hl) (by rw [← h, Equiv.symm_apply_apply])
    rw [Function.update_of_ne hne]
  rw [hsplit, hsplit, hsplit]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma xi_add_smul {d k : ℕ} (ρ O Y : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) :
    xi ρ (O + (c : ℂ) • Y) k = xi ρ O k + c * xi ρ Y k := by
  unfold xi
  simp_rw [S3Aux.permTrace_eq_pt, rhoThenObs_update, pt_update_add]
  rw [Finset.sum_add_distrib, mul_add, Complex.add_re, ← Finset.mul_sum, mul_left_comm,
    Complex.re_ofReal_mul]

lemma exists_shift_psd {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (hO : O.IsHermitian) :
    ∃ c : ℝ, 0 ≤ c ∧ (O + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
  set c : ℝ := ∑ i, |hO.eigenvalues i| with hc
  refine ⟨c, Finset.sum_nonneg (fun i _ => abs_nonneg _), ?_⟩
  set U : Matrix (Fin d) (Fin d) ℂ := (hO.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hU
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hO.eigenvectorUnitary.2
  have hspec : O = U * Matrix.diagonal (RCLike.ofReal ∘ hO.eigenvalues) * star U := by
    conv_lhs => rw [hO.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
  have heq : O + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      U * Matrix.diagonal (fun i => ((hO.eigenvalues i + c : ℝ) : ℂ)) * Uᴴ := by
    have hd : Matrix.diagonal (fun i => ((hO.eigenvalues i + c : ℝ) : ℂ)) =
        Matrix.diagonal (RCLike.ofReal ∘ hO.eigenvalues) + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.diagonal_apply_ne _ h, h]
    rw [hd, ← Matrix.star_eq_conjTranspose]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [hUU]
    conv_lhs => rw [hspec]
  rw [heq]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  refine Matrix.PosSemidef.diagonal (fun i => ?_)
  have h1 : -hO.eigenvalues i ≤ c := by
    have := Finset.single_le_sum (f := fun i => |hO.eigenvalues i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 := neg_abs_le (hO.eigenvalues i)
    linarith
  exact Complex.zero_le_real.mpr (by linarith)

lemma bornProb_one {d : ℕ} (V : U d) (x : Fin d) : bornProb 1 V x = 1 := by
  unfold bornProb
  rw [Matrix.mul_one, Matrix.mem_unitaryGroup_iff.mp V.2]
  simp

lemma haar_mixed_herm {d k : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (hO : O.IsHermitian) (μH : Measure (U d)) (hH : IsHaarProb μH) (x : Fin d) :
    ∫ V, bornProb O V x * bornProb ρ V x ^ k ∂μH = xi ρ O k / kappa d (k + 1) := by
  haveI := hH.1
  obtain ⟨c, hc, hpsd⟩ := exists_shift_psd O hO
  have h1 := haar_mixed (k := k) ρ _ hρ hpsd μH hH x
  have h2 := haar_mixed (k := k) ρ 1 hρ Matrix.PosSemidef.one μH hH x
  simp_rw [bornProb_add_smul, bornProb_one, add_mul, mul_one] at h1
  simp_rw [bornProb_one, one_mul] at h2
  rw [integral_add, integral_const_mul, h2, xi_add_smul] at h1
  · have hκ := kappa_pos d (k + 1) (Fin.pos x)
    field_simp at h1 ⊢
    linarith
  · exact ((continuous_bornProb O x).mul ((continuous_bornProb ρ x).pow k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul ((continuous_bornProb ρ x).pow k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end S1Aux

theorem solution (n k NM : ℕ) (hk : 1 ≤ k) (hkNM : k ≤ NM) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hρ : IsDensity ρ) (hO : O.IsHermitian) (μH ν : Measure (U (2 ^ n)))
    (hH : IsHaarProb μH) (hν : IsExactDesign μH ν (k + 1)) :
    expect (cbneSetting ν ρ NM) (fun x => Gammahat O k x.1 x.2) = xi ρ O k := by
  haveI := hν.1; haveI := hH.1
  have hd : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hκ := S1Aux.kappa_pos (2 ^ n) (k + 1) (by positivity)
  rw [S1Aux.expect_Gammahat_eq n k NM hk hkNM ρ O hρ ν]
  have hA : ∀ j, (rhoThenObs (k := k) ρ O j).IsHermitian := by
    intro j; unfold rhoThenObs; split_ifs
    · exact hρ.1.1
    · exact hO
  have htrans : ∀ x : Fin (2 ^ n), ∫ V, bornProb O V x * bornProb ρ V x ^ k ∂ν =
      ∫ V, bornProb O V x * bornProb ρ V x ^ k ∂μH := by
    intro x
    have h1 := S1Aux.integral_born_prod (rhoThenObs (k := k) ρ O) hA ν x
    have h2 := S1Aux.integral_born_prod (rhoThenObs (k := k) ρ O) hA μH x
    simp only [S1Aux.prod_rhoThenObs] at h1 h2
    rw [h1, h2, hν.2]
  simp_rw [htrans, S1Aux.haar_mixed_herm ρ O hρ hO μH hH]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
