-- Prove2me | solution 1 for WitnessExpansion.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:56:10.325714+00:00
-- url     : https://prove2.me/submissions/023c2908-0f16-43bb-8916-29c0c1ec632e

import Mathlib
import Definitions.hex_9c.hex_1d.Def_WitnessExpansion_Entanglement
import Theorems.hex_0e.hex_15.Thm_WitnessExpansion_lemma_1

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

open WitnessExpansion

namespace T3

variable {d : ℕ}

lemma kron_mem (UA UB : unitaryGroup (Fin d) ℂ) :
    (UA : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (UB : Matrix (Fin d) (Fin d) ℂ) ∈ unitaryGroup (Bip d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp UA.2, Matrix.mem_unitaryGroup_iff.mp UB.2, one_kronecker_one]

/-- The product unitaries as a subgroup. -/
def prodSub (d : ℕ) : Subgroup (unitaryGroup (Bip d) ℂ) where
  carrier := {U | ∃ UA UB : unitaryGroup (Fin d) ℂ,
    (U : Matrix (Bip d) (Bip d) ℂ) = (UA : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (UB : Matrix (Fin d) (Fin d) ℂ)}
  mul_mem' := by
    rintro U V ⟨UA, UB, hU⟩ ⟨VA, VB, hV⟩
    refine ⟨UA * VA, UB * VB, ?_⟩
    show (U : Matrix (Bip d) (Bip d) ℂ) * (V : Matrix (Bip d) (Bip d) ℂ) = _
    rw [hU, hV, ← mul_kronecker_mul]
    rfl
  one_mem' := ⟨1, 1, by
    show (1 : Matrix (Bip d) (Bip d) ℂ) = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
    rw [one_kronecker_one]⟩
  inv_mem' := by
    rintro U ⟨UA, UB, hU⟩
    refine ⟨UA⁻¹, UB⁻¹, ?_⟩
    show star (U : Matrix (Bip d) (Bip d) ℂ) = star (UA : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ star (UB : Matrix (Fin d) (Fin d) ℂ)
    rw [hU, Matrix.star_eq_conjTranspose, conjTranspose_kronecker]
    rfl

lemma local_eq : localUnitaries d = prodSub d := by
  apply le_antisymm
  · rw [localUnitaries, Subgroup.closure_le]
    intro U hU
    exact hU
  · intro U hU
    exact Subgroup.subset_closure hU

lemma cont_kron : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
    (p.1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.2 : Matrix (Fin d) (Fin d) ℂ)) := by
  have c1 : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (p.1 : Matrix (Fin d) (Fin d) ℂ)) := continuous_subtype_val.comp continuous_fst
  have c2 : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (p.2 : Matrix (Fin d) (Fin d) ℂ)) := continuous_subtype_val.comp continuous_snd
  refine continuous_pi (fun a => continuous_pi (fun b => ?_))
  simp only [kroneckerMap_apply]
  have h1 : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (p.1 : Matrix (Fin d) (Fin d) ℂ) a.1 b.1) :=
    (continuous_apply b.1).comp ((continuous_apply a.1).comp c1)
  have h2 : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (p.2 : Matrix (Fin d) (Fin d) ℂ) a.2 b.2) :=
    (continuous_apply b.2).comp ((continuous_apply a.2).comp c2)
  exact h1.mul h2

lemma local_closed : IsClosed (localUnitaries d : Set (unitaryGroup (Bip d) ℂ)) := by
  rw [local_eq]
  have hc : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (⟨(p.1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.2 : Matrix (Fin d) (Fin d) ℂ), kron_mem p.1 p.2⟩ :
        unitaryGroup (Bip d) ℂ)) := cont_kron.subtype_mk _
  have : ((prodSub d : Subgroup (unitaryGroup (Bip d) ℂ)) : Set (unitaryGroup (Bip d) ℂ)) =
      Set.range (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (⟨(p.1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.2 : Matrix (Fin d) (Fin d) ℂ), kron_mem p.1 p.2⟩ :
        unitaryGroup (Bip d) ℂ)) := by
    ext U
    constructor
    · rintro ⟨UA, UB, hU⟩
      exact ⟨(UA, UB), Subtype.ext hU.symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, p.2, rfl⟩
  rw [this]
  exact (isCompact_range hc).isClosed

/-- `Tr(S X) = Σ_{i,μ} X_{(μ,i),(i,μ)}`. -/
lemma trace_swap (X : Matrix (Bip d) (Bip d) ℂ) :
    (swapOp d * X).trace = ∑ i : Fin d, ∑ μ : Fin d, X (μ, i) (i, μ) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun μ _ => ?_))
  rw [Finset.sum_eq_single (μ, i)]
  · simp [swapOp]
  · intro b _ hb
    simp only [swapOp]
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    apply hb
    exact Prod.ext h2.symm h1.symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma maxEnt_mulVec (VA VB : Matrix (Fin d) (Fin d) ℂ) (i μ : Fin d) :
    ((VA ⊗ₖ VB) *ᵥ maxEntVec d) (i, μ) = ((Real.sqrt d)⁻¹ : ℂ) * ∑ t, VA i t * VB μ t := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, maxEntVec, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_eq_single t]
  · simp only [if_true]
    ring
  · intro b _ hb
    rw [if_neg (Ne.symm hb), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma trace_eq_sum (M ρ : Matrix (Bip d) (Bip d) ℂ) :
    (M * ρ).trace = ∑ x, ∑ y, M y x * ρ x y := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]

/-- The involution `((a₁,a₂),(b₁,b₂)) ↦ ((a₁,b₂),(b₁,a₂))`. -/
def swapE (d : ℕ) : (Bip d × Bip d) ≃ (Bip d × Bip d) where
  toFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  invFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  left_inv p := by simp
  right_inv p := by simp

lemma expect_eq_sum (ρ : Matrix (Bip d) (Bip d) ℂ) (Φ : Bip d → ℂ) :
    expect (partialTransposeB ρ) Φ =
      ∑ x, ∑ y, star (Φ (x.1, y.2)) * Φ (y.1, x.2) * ρ x y := by
  unfold expect partialTransposeB
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.sum_product']
  simp only [Finset.univ_product_univ]
  exact Fintype.sum_equiv (swapE d) _ _ (fun p => by simp only [swapE, Equiv.coe_fn_mk]; ring)

lemma swap_entry (W : Matrix (Bip d) (Bip d) ℂ) (a b : Bip d) :
    (Wᴴ * swapOp d * W) a b = ∑ y : Bip d, star (W (y.2, y.1) a) * W y b := by
  simp only [Matrix.mul_apply, conjTranspose_apply, swapOp]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_eq_single (y.2, y.1)]
  · simp
  · intro x _ hx
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    exact hx (Prod.ext h1 h2)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma key (UA UB : Matrix (Fin d) (Fin d) ℂ) (ρ : Matrix (Bip d) (Bip d) ℂ) :
    ((UA ⊗ₖ UB)ᴴ * swapOp d * (UA ⊗ₖ UB) * ρ).trace =
      (d : ℂ) * expect (partialTransposeB ρ) ((UAᴴ ⊗ₖ UBᵀ) *ᵥ maxEntVec d) := by
  rw [trace_eq_sum, expect_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hd : 0 < d := Fin.pos x.1
  rw [swap_entry, maxEnt_mulVec, maxEnt_mulVec]
  set c : ℂ := ((Real.sqrt d)⁻¹ : ℂ) with hc
  have hs : c * c * (d : ℂ) = 1 := by
    rw [hc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
    simp [hd.ne']
  have hst : star c = c := by
    rw [hc, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  simp only [star_mul', hst, star_sum, conjTranspose_apply, transpose_apply, kroneckerMap_apply,
    star_star]
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun μ _ => ?_))
  simp only [Complex.star_def]
  linear_combination (-((starRingEnd ℂ) (UA μ y.1) * (starRingEnd ℂ) (UB i y.2) * UA i x.1 * UB μ x.2 *
    ρ x y)) * hs

lemma wexp_kron (UA UB : unitaryGroup (Fin d) ℂ) (U : unitaryGroup (Bip d) ℂ)
    (hU : (U : Matrix (Bip d) (Bip d) ℂ) = (UA : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (UB : Matrix (Fin d) (Fin d) ℂ))
    (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : ρ.trace = 1) :
    wexp (swapStd d) U ρ = 1 - (d : ℝ) * (expect (partialTransposeB ρ)
      (((UA : Matrix (Fin d) (Fin d) ℂ)ᴴ ⊗ₖ (UB : Matrix (Fin d) (Fin d) ℂ)ᵀ) *ᵥ maxEntVec d)).re := by
  unfold wexp swapStd
  have hUU : star (U : Matrix (Bip d) (Bip d) ℂ) * (U : Matrix (Bip d) (Bip d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, hUU, Matrix.one_mul,
    Matrix.trace_sub, hρ, Matrix.star_eq_conjTranspose, hU, key, Complex.sub_re, Complex.one_re]
  simp [Complex.mul_re]

/-- The value set `{Re⟨Φ|ρ^{T_B}|Φ⟩ : Φ ∈ ME_d}`. -/
def Xset (ρ : Matrix (Bip d) (Bip d) ℂ) : Set ℝ :=
  {x : ℝ | ∃ Φ ∈ maxEntOrbit d, x = (expect (partialTransposeB ρ) Φ).re}

lemma val_mem (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : ρ.trace = 1) (U : unitaryGroup (Bip d) ℂ)
    (hU : U ∈ localUnitaries d) : ∃ x ∈ Xset ρ, wexp (swapStd d) U ρ = 1 - (d : ℝ) * x := by
  rw [local_eq] at hU
  obtain ⟨UA, UB, hU⟩ := hU
  refine ⟨_, ⟨_, ⟨⟨star (UA : Matrix (Fin d) (Fin d) ℂ), Unitary.star_mem UA.2⟩,
    ⟨(UB : Matrix (Fin d) (Fin d) ℂ)ᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr UB.2⟩, rfl⟩, rfl⟩,
    wexp_kron UA UB U hU ρ hρ⟩

lemma val_attain (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : ρ.trace = 1) (x : ℝ) (hx : x ∈ Xset ρ) :
    ∃ U ∈ localUnitaries d, wexp (swapStd d) U ρ = 1 - (d : ℝ) * x := by
  obtain ⟨Φ, ⟨VA, VB, rfl⟩, rfl⟩ := hx
  set UA : unitaryGroup (Fin d) ℂ := ⟨star (VA : Matrix (Fin d) (Fin d) ℂ), Unitary.star_mem VA.2⟩
  set UB : unitaryGroup (Fin d) ℂ :=
    ⟨(VB : Matrix (Fin d) (Fin d) ℂ)ᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr VB.2⟩
  refine ⟨⟨(UA : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (UB : Matrix (Fin d) (Fin d) ℂ), kron_mem UA UB⟩,
    Subgroup.subset_closure ⟨UA, UB, rfl⟩, ?_⟩
  rw [wexp_kron UA UB _ rfl ρ hρ]
  congr 4
  simp [UA, UB, Matrix.star_eq_conjTranspose]

lemma cont_g (ρ : Matrix (Bip d) (Bip d) ℂ) :
    Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (expect (partialTransposeB ρ) (((p.1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.2 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
        maxEntVec d)).re) := by
  have hv : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      ((p.1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.2 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ maxEntVec d) :=
    cont_kron.matrix_mulVec continuous_const
  unfold expect
  exact Complex.continuous_re.comp (hv.star.dotProduct (continuous_const.matrix_mulVec hv))

lemma exists_least (ρ : Matrix (Bip d) (Bip d) ℂ) : ∃ m, IsLeast (Xset ρ) m := by
  have hrange : Xset ρ = Set.range (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (expect (partialTransposeB ρ) (((p.1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.2 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
        maxEntVec d)).re) := by
    ext x
    constructor
    · rintro ⟨Φ, ⟨VA, VB, rfl⟩, rfl⟩
      exact ⟨(VA, VB), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨p.1, p.2, rfl⟩, rfl⟩
  rw [hrange]
  exact (isCompact_range (cont_g ρ)).exists_isLeast (Set.range_nonempty _)

lemma haar_prob (G : Subgroup (unitaryGroup (Bip d) ℂ)) : IsProbabilityMeasure (haarProb G) := by
  constructor
  unfold haarProb
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure))
  simpa using this

lemma haar_null (G : Subgroup (unitaryGroup (Bip d) ℂ)) (hG : IsClosed (G : Set (unitaryGroup (Bip d) ℂ))) :
    haarProb G (G : Set (unitaryGroup (Bip d) ℂ))ᶜ = 0 := by
  unfold haarProb
  rw [Measure.map_apply measurable_subtype_coe hG.measurableSet.compl]
  have : (Subtype.val ⁻¹' ((G : Set (unitaryGroup (Bip d) ℂ))ᶜ) : Set G.topologicalClosure) = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    have hx : (x : unitaryGroup (Bip d) ℂ) ∈ (G.topologicalClosure : Set (unitaryGroup (Bip d) ℂ)) := x.2
    rwa [Subgroup.topologicalClosure_coe, hG.closure_eq] at hx
  rw [this, measure_empty]

lemma swap_herm : (swapOp d)ᴴ = swapOp d := by
  ext a b
  simp only [conjTranspose_apply, swapOp]
  by_cases h : b.1 = a.2 ∧ b.2 = a.1
  · rw [if_pos h, if_pos ⟨h.2.symm, h.1.symm⟩]; simp
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.symm, h'.1.symm⟩)]; simp

lemma swap_sq : swapOp d * swapOp d = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (a.2, a.1)]
  · simp only [swapOp, Matrix.one_apply, true_and, if_true, one_mul]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2⟩
      exact h (Prod.ext h2 h1)
  · intro c _ hc
    simp only [swapOp]
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    exact hc (Prod.ext h2.symm h1.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma swapStd_psd : (swapStd d).PosSemidef := by
  have h : swapStd d = ((1 / 2 : ℝ) : ℂ) • ((1 - swapOp d)ᴴ * (1 - swapOp d)) := by
    rw [conjTranspose_sub, conjTranspose_one, swap_herm, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, swap_sq, swapStd]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast
    ring
  rw [h]
  exact (posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.mpr (by norm_num))

open scoped MatrixOrder in
lemma trace_nonneg_of_psd {κ : Type*} [Fintype κ] [DecidableEq κ] (A X : Matrix κ κ ℂ)
    (hA : A.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (A * X).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h := (hA.mul_mul_conjTranspose_same B).trace_nonneg
  rw [Matrix.star_eq_conjTranspose]
  exact (Complex.nonneg_iff.mp h).1

lemma wexp_nonneg (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : ρ.PosSemidef) (U : unitaryGroup (Bip d) ℂ) :
    0 ≤ wexp (swapStd d) U ρ := by
  unfold wexp
  have h : (star (U : Matrix (Bip d) (Bip d) ℂ) * swapStd d * (U : Matrix (Bip d) (Bip d) ℂ)).PosSemidef := by
    rw [Matrix.star_eq_conjTranspose]
    exact swapStd_psd.conjTranspose_mul_mul_same _
  exact trace_nonneg_of_psd _ _ h hρ

lemma wexp_cont (ρ : Matrix (Bip d) (Bip d) ℂ) :
    Continuous (fun U : unitaryGroup (Bip d) ℂ => wexp (swapStd d) U ρ) := by
  unfold wexp
  have hU : Continuous (fun U : unitaryGroup (Bip d) ℂ => (U : Matrix (Bip d) (Bip d) ℂ)) :=
    continuous_subtype_val
  exact Complex.continuous_re.comp ((((hU.star.matrix_mul continuous_const).matrix_mul hU).matrix_mul
    continuous_const).matrix_trace)

lemma integrable_pow (G : Subgroup (unitaryGroup (Bip d) ℂ)) (ρ : Matrix (Bip d) (Bip d) ℂ) (α : ℕ) :
    Integrable (fun U => (wexp (swapStd d) U ρ) ^ α) (haarProb G) := by
  have := haar_prob G
  have hc : Continuous (fun U : unitaryGroup (Bip d) ℂ => (wexp (swapStd d) U ρ) ^ α) :=
    (wexp_cont ρ).pow α
  obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
  exact Integrable.of_bound hc.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC _ ⟨x, rfl⟩)

lemma tendsto_root (c : ℝ) (hc : 0 < c) :
    Tendsto (fun α : ℕ => c ^ ((α : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun α : ℕ => ((α : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcont : Continuous (fun y : ℝ => c ^ y) := by
    have : (fun y : ℝ => c ^ y) = fun y => Real.exp (Real.log c * y) := by
      funext y; rw [Real.rpow_def_of_pos hc]
    rw [this]
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have := (hcont.tendsto 0).comp h0
  rw [Real.rpow_zero] at this
  exact this

lemma lim_norm (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : IsState ρ) (m : ℝ) (hm : IsLeast (Xset ρ) m) :
    Tendsto (fun α : ℕ => weNorm (swapStd d) (localUnitaries d) α ρ) atTop (𝓝 (1 - (d : ℝ) * m)) := by
  set G := localUnitaries d with hGdef
  have := haar_prob G
  have hG : IsClosed (G : Set (unitaryGroup (Bip d) ℂ)) := local_closed
  set f : unitaryGroup (Bip d) ℂ → ℝ := fun U => wexp (swapStd d) U ρ with hfdef
  have hf : Continuous f := wexp_cont ρ
  have hf0 : ∀ U, 0 ≤ f U := wexp_nonneg ρ hρ.1
  set M : ℝ := 1 - (d : ℝ) * m with hMdef
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hfM : ∀ U ∈ G, f U ≤ M := by
    intro U hU
    obtain ⟨x, hx, hfx⟩ := val_mem ρ hρ.2 U hU
    have := hm.2 hx
    show wexp (swapStd d) U ρ ≤ M
    rw [hfx, hMdef]
    nlinarith
  obtain ⟨U0, hU0G, hU0⟩ := val_attain ρ hρ.2 m hm.1
  have hM0 : 0 ≤ M := by
    have := hf0 U0
    simp only [hfdef] at this
    rw [hU0] at this
    exact this
  have hint : ∀ α : ℕ, Integrable (fun U => f U ^ α) (haarProb G) := integrable_pow G ρ
  have hmom0 : ∀ α : ℕ, 0 ≤ ∫ U, f U ^ α ∂(haarProb G) :=
    fun α => integral_nonneg (fun U => pow_nonneg (hf0 U) α)
  have hae : ∀ᵐ U ∂(haarProb G), U ∈ G := by
    rw [ae_iff]
    exact haar_null G hG
  have hup : ∀ α : ℕ, ∫ U, f U ^ α ∂(haarProb G) ≤ M ^ α := by
    intro α
    calc ∫ U, f U ^ α ∂(haarProb G) ≤ ∫ U, M ^ α ∂(haarProb G) :=
          integral_mono_ae (hint α) (integrable_const _)
            (hae.mono (fun U hU => pow_le_pow_left₀ (hf0 U) (hfM U hU) α))
      _ = M ^ α := by simp
  have hnorm : ∀ α : ℕ, weNorm (swapStd d) G α ρ = (∫ U, f U ^ α ∂(haarProb G)) ^ ((α : ℝ)⁻¹) :=
    fun α => rfl
  rw [tendsto_order]
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact Eventually.of_forall (fun α => by
        rw [hnorm]
        exact lt_of_lt_of_le ha0 (Real.rpow_nonneg (hmom0 α) _))
    · set ε : ℝ := (M - a) / 2 with hε
      set V : Set (unitaryGroup (Bip d) ℂ) := {U | M - ε < f U} with hVdef
      have hV : IsOpen V := isOpen_lt continuous_const hf
      have hne : (V ∩ (G : Set (unitaryGroup (Bip d) ℂ))).Nonempty := by
        refine ⟨U0, ?_, hU0G⟩
        show M - ε < f U0
        simp only [hfdef]
        rw [hU0]
        linarith
      have hpos := WitnessExpansion.lemma_1 G hG V hV hne
      set c : ℝ := ((haarProb G) (V ∩ (G : Set (unitaryGroup (Bip d) ℂ)))).toReal with hcdef
      have hc : 0 < c := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
      have hlow : ∀ α : ℕ, 1 ≤ α → c ^ ((α : ℝ)⁻¹) * (M - ε) ≤ weNorm (swapStd d) G α ρ := by
        intro α hα
        have hMe : 0 ≤ M - ε := by rw [hε]; linarith
        have h1 : c * (M - ε) ^ α ≤ ∫ U, f U ^ α ∂(haarProb G) := by
          have hmeas : MeasurableSet (V ∩ (G : Set (unitaryGroup (Bip d) ℂ))) :=
            hV.measurableSet.inter hG.measurableSet
          have hI : ∫ U, (V ∩ (G : Set (unitaryGroup (Bip d) ℂ))).indicator (fun _ => (M - ε) ^ α) U
              ∂(haarProb G) = c * (M - ε) ^ α := by
            rw [integral_indicator_const _ hmeas, smul_eq_mul, hcdef]
            rfl
          rw [← hI]
          apply integral_mono ((integrable_const _).indicator hmeas) (hint α)
          intro U
          by_cases hU : U ∈ V ∩ (G : Set (unitaryGroup (Bip d) ℂ))
          · rw [Set.indicator_of_mem hU]
            exact pow_le_pow_left₀ hMe (le_of_lt hU.1) α
          · rw [Set.indicator_of_notMem hU]
            exact pow_nonneg (hf0 U) α
        rw [hnorm]
        calc c ^ ((α : ℝ)⁻¹) * (M - ε) = (c * (M - ε) ^ α) ^ ((α : ℝ)⁻¹) := by
              rw [Real.mul_rpow hc.le (pow_nonneg hMe α), Real.pow_rpow_inv_natCast hMe (by omega)]
          _ ≤ (∫ U, f U ^ α ∂(haarProb G)) ^ ((α : ℝ)⁻¹) :=
              Real.rpow_le_rpow (mul_nonneg hc.le (pow_nonneg hMe α)) h1 (by positivity)
      have hlim : Tendsto (fun α : ℕ => c ^ ((α : ℝ)⁻¹) * (M - ε)) atTop (𝓝 (M - ε)) := by
        have := (tendsto_root c hc).mul_const (M - ε)
        simpa using this
      have hev := hlim.eventually (lt_mem_nhds (show a < M - ε by rw [hε]; linarith))
      filter_upwards [hev, eventually_ge_atTop 1] with α h1 h2
      exact lt_of_lt_of_le h1 (hlow α h2)
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with α hα
    rw [hnorm]
    calc (∫ U, f U ^ α ∂(haarProb G)) ^ ((α : ℝ)⁻¹) ≤ (M ^ α) ^ ((α : ℝ)⁻¹) :=
          Real.rpow_le_rpow (hmom0 α) (hup α) (by positivity)
      _ = M := Real.pow_rpow_inv_natCast hM0 (by omega)
      _ < b := hb

lemma rsmul_eq (a : ℝ) (x : Matrix (Bip d) (Bip d) ℂ) : a • x = (a : ℂ) • x := by
  ext i j
  simp [Complex.real_smul]

lemma ptrans_add_smul (a b : ℝ) (x y : Matrix (Bip d) (Bip d) ℂ) :
    partialTransposeB (a • x + b • y) = a • partialTransposeB x + b • partialTransposeB y := by
  ext i j
  simp [partialTransposeB]

lemma psd_comb {x y : Matrix (Bip d) (Bip d) ℂ} (hx : x.PosSemidef) (hy : y.PosSemidef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a • x + b • y).PosSemidef := by
  rw [rsmul_eq, rsmul_eq]
  exact (hx.smul (Complex.zero_le_real.mpr ha)).add (hy.smul (Complex.zero_le_real.mpr hb))

lemma sep_props (σ : Matrix (Bip d) (Bip d) ℂ) (hσ : σ ∈ sepStates d) :
    σ.PosSemidef ∧ σ.trace = 1 ∧ (partialTransposeB σ).PosSemidef := by
  have hconv : Convex ℝ {σ : Matrix (Bip d) (Bip d) ℂ | σ.PosSemidef ∧ σ.trace = 1 ∧
      (partialTransposeB σ).PosSemidef} := by
    intro x hx y hy a b ha hb hab
    refine ⟨psd_comb hx.1 hy.1 ha hb, ?_, ?_⟩
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hx.2.1, hy.2.1, Complex.real_smul,
        Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
    · rw [ptrans_add_smul]
      exact psd_comb hx.2.2 hy.2.2 ha hb
  refine convexHull_min ?_ hconv hσ
  rintro _ ⟨σA, σB, hA, hB, rfl⟩
  refine ⟨hA.1.kronecker hB.1, ?_, ?_⟩
  · rw [Matrix.trace_kronecker, hA.2, hB.2, one_mul]
  · have : partialTransposeB (σA ⊗ₖ σB) = σA ⊗ₖ σBᵀ := by
      ext a b
      simp [partialTransposeB, kroneckerMap_apply, transpose_apply]
    rw [this]
    exact hA.1.kronecker hB.1.transpose

lemma expect_re_nonneg (X : Matrix (Bip d) (Bip d) ℂ) (hX : X.PosSemidef) (Φ : Bip d → ℂ) :
    0 ≤ (expect X Φ).re := by
  unfold expect
  exact (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg Φ)).1

lemma xset_nonneg (σ : Matrix (Bip d) (Bip d) ℂ) (hσ : σ ∈ sepStates d) :
    ∀ x ∈ Xset σ, 0 ≤ x := by
  rintro x ⟨Φ, _, rfl⟩
  exact expect_re_nonneg _ (sep_props σ hσ).2.2 Φ

lemma norm_le_of_bound (σ : Matrix (Bip d) (Bip d) ℂ) (hσ : σ.PosSemidef) (B : ℝ) (hB : 0 ≤ B)
    (hfB : ∀ U ∈ localUnitaries d, wexp (swapStd d) U σ ≤ B) (α : ℕ) (hα : 1 ≤ α) :
    weNorm (swapStd d) (localUnitaries d) α σ ≤ B := by
  have := haar_prob (localUnitaries d)
  have hG : IsClosed ((localUnitaries d : Subgroup (unitaryGroup (Bip d) ℂ)) : Set (unitaryGroup (Bip d) ℂ)) :=
    local_closed
  have hae : ∀ᵐ U ∂(haarProb (localUnitaries d)), U ∈ localUnitaries d := by
    rw [ae_iff]
    exact haar_null _ hG
  have hf0 : ∀ U, 0 ≤ wexp (swapStd d) U σ := wexp_nonneg σ hσ
  have hup : ∫ U, (wexp (swapStd d) U σ) ^ α ∂(haarProb (localUnitaries d)) ≤ B ^ α := by
    calc ∫ U, (wexp (swapStd d) U σ) ^ α ∂(haarProb (localUnitaries d))
        ≤ ∫ U, B ^ α ∂(haarProb (localUnitaries d)) :=
          integral_mono_ae (integrable_pow _ σ α) (integrable_const _)
            (hae.mono (fun U hU => pow_le_pow_left₀ (hf0 U) (hfB U hU) α))
      _ = B ^ α := by simp
  have h0 : 0 ≤ ∫ U, (wexp (swapStd d) U σ) ^ α ∂(haarProb (localUnitaries d)) :=
    integral_nonneg (fun U => pow_nonneg (hf0 U) α)
  show (∫ U, (wexp (swapStd d) U σ) ^ α ∂(haarProb (localUnitaries d))) ^ ((α : ℝ)⁻¹) ≤ B
  calc (∫ U, (wexp (swapStd d) U σ) ^ α ∂(haarProb (localUnitaries d))) ^ ((α : ℝ)⁻¹)
      ≤ (B ^ α) ^ ((α : ℝ)⁻¹) := Real.rpow_le_rpow h0 hup (by positivity)
    _ = B := Real.pow_rpow_inv_natCast hB (by omega)

/-- A permutation matrix. -/
def permM (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℂ := fun i j => if σ i = j then 1 else 0

lemma permM_mem (σ : Equiv.Perm (Fin d)) : permM σ ∈ unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, permM]
  rw [Finset.sum_eq_single (σ i)]
  · simp only [if_true, one_mul]
    by_cases h : i = k
    · subst h; simp
    · rw [if_neg (show ¬ σ k = σ i from fun h' => h (σ.injective h').symm), if_neg h, star_zero]
  · intro j _ hj
    rw [if_neg (Ne.symm hj), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma wexp_le_one (σ : Matrix (Bip d) (Bip d) ℂ) (hσ : σ ∈ sepStates d) :
    ∀ U ∈ localUnitaries d, wexp (swapStd d) U σ ≤ 1 := by
  intro U hU
  obtain ⟨x, hx, hfx⟩ := val_mem σ (sep_props σ hσ).2.1 U hU
  have := xset_nonneg σ hσ x hx
  rw [hfx]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

lemma bdd_norm (α : ℕ) (hα : 1 ≤ α) :
    ∀ y ∈ (fun σ => weNorm (swapStd d) (localUnitaries d) α σ) '' sepStates d, y ≤ 1 := by
  rintro y ⟨σ, hσ, rfl⟩
  exact norm_le_of_bound σ (sep_props σ hσ).1 1 zero_le_one (wexp_le_one σ hσ) α hα

end T3

open T3 in
theorem solution (d : ℕ) (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : IsState ρ) :
    (∃ m : ℝ, IsLeast {x : ℝ | ∃ Φ ∈ maxEntOrbit d, x = (expect (partialTransposeB ρ) Φ).re} m) ∧
    (∀ m : ℝ, IsLeast {x : ℝ | ∃ Φ ∈ maxEntOrbit d, x = (expect (partialTransposeB ρ) Φ).re} m →
      Tendsto (fun α : ℕ => weNorm (swapStd d) (localUnitaries d) α ρ) atTop
        (𝓝 (1 - (d : ℝ) * m))) ∧
    (2 ≤ d →
      Tendsto (fun α : ℕ => weThreshold (swapStd d) (localUnitaries d) α (sepStates d)) atTop
        (𝓝 1)) ∧
    ((∃ Φ ∈ maxEntOrbit d, (expect (partialTransposeB ρ) Φ).re < 0) → ρ ∉ sepStates d) := by
  refine ⟨exists_least ρ, fun m hm => lim_norm ρ hρ m hm, ?_, ?_⟩
  · intro hd
    set i0 : Fin d := ⟨0, by omega⟩ with hi0
    set i1 : Fin d := ⟨1, by omega⟩ with hi1
    have hne : i1 ≠ i0 := by
      intro h
      have := congrArg Fin.val h
      simp [hi0, hi1] at this
    set e : Fin d → ℂ := Pi.single i0 1 with he
    set E : Matrix (Fin d) (Fin d) ℂ := proj e with hE
    have hEst : IsState E := by
      refine ⟨Matrix.posSemidef_vecMulVec_self_star e, ?_⟩
      rw [hE, proj, Matrix.trace]
      simp [he, Matrix.vecMulVec_apply, Pi.single_apply]
    set σ0 : Matrix (Bip d) (Bip d) ℂ := E ⊗ₖ E with hσ0
    have hsep0 : σ0 ∈ sepStates d := subset_convexHull ℝ _ ⟨E, E, hEst, hEst, rfl⟩
    have hσ0st : IsState σ0 := ⟨(sep_props σ0 hsep0).1, (sep_props σ0 hsep0).2.1⟩
    -- the vector Φ with Φ(i0,i0) = 0
    set P : unitaryGroup (Fin d) ℂ := ⟨permM (Equiv.swap i0 i1), permM_mem _⟩ with hP
    set Φ : Bip d → ℂ := ((1 : unitaryGroup (Fin d) ℂ) ⊗ₖ (P : Matrix (Fin d) (Fin d) ℂ) : Matrix (Bip d) (Bip d) ℂ) *ᵥ
      maxEntVec d with hΦ
    have hΦ0 : Φ (i0, i0) = 0 := by
      rw [hΦ, maxEnt_mulVec]
      rw [Finset.sum_eq_zero, mul_zero]
      intro t _
      simp only [hP, permM]
      rw [Equiv.swap_apply_left]
      by_cases ht : i0 = t
      · subst ht
        rw [if_neg hne, mul_zero]
      · show (1 : Matrix (Fin d) (Fin d) ℂ) i0 t * _ = 0
        rw [Matrix.one_apply_ne ht, zero_mul]
    have hzero : partialTransposeB σ0 *ᵥ Φ = 0 := by
      funext a
      simp only [mulVec, dotProduct, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro b _
      by_cases hb : b = (i0, i0)
      · rw [hb, hΦ0, mul_zero]
      · have : partialTransposeB σ0 a b = 0 := by
          simp only [partialTransposeB, hσ0, kroneckerMap_apply, hE, proj, Matrix.vecMulVec_apply,
            Pi.star_apply, he]
          by_cases h1 : b.1 = i0
          · have h2 : b.2 ≠ i0 := fun h2 => hb (Prod.ext h1 h2)
            rw [Pi.single_eq_of_ne h2]
            simp
          · rw [Pi.single_eq_of_ne h1]
            simp
        rw [this, zero_mul]
    have hleast : IsLeast (Xset σ0) 0 := by
      refine ⟨⟨Φ, ⟨1, P, rfl⟩, ?_⟩, xset_nonneg σ0 hsep0⟩
      unfold expect
      rw [hzero, dotProduct_zero, Complex.zero_re]
    have hlim0 := lim_norm σ0 hσ0st 0 hleast
    rw [mul_zero, sub_zero] at hlim0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim0 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with α hα
      exact le_csSup ⟨1, bdd_norm α hα⟩ ⟨σ0, hsep0, rfl⟩
    · filter_upwards [eventually_ge_atTop 1] with α hα
      exact csSup_le ⟨_, σ0, hsep0, rfl⟩ (bdd_norm α hα)
  · rintro ⟨Φ, hΦ, hneg⟩ hsep
    have := expect_re_nonneg _ (sep_props ρ hsep).2.2 Φ
    linarith
