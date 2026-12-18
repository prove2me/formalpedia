-- Prove2me | solution 1 for PlanckThermal.eq_A5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:14:05.178532+00:00
-- url     : https://prove2.me/submissions/96e4047a-3e91-43fb-ba6c-b5ccca53ef8c

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Theorems.hex_67.hex_7c.Thm_WildeQIT_Gentle_theorem_9_2_1

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace A5Bures

open WildeQIT WildeQIT.Gentle

lemma cs {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  have hu : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ ^ 2 = (star u ⬝ᵥ u).re := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  have hv : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 = (star v ⬝ᵥ v).re := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  rw [← hu, ← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

variable {a : Type} [Fintype a] [DecidableEq a]

lemma sqrt_conjTranspose (A : Matrix a a ℂ) : (CFC.sqrt A)ᴴ = CFC.sqrt A := by
  change star (CFC.sqrt A) = CFC.sqrt A
  exact (CFC.sqrt_nonneg A).star_eq

lemma traceNorm_nonneg' {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : 0 ≤ WildeQIT.traceNorm M := by
  unfold WildeQIT.traceNorm
  have h : (CFC.sqrt (Mᴴ * M)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

/-- canonical purification on the reference system `a` -/
noncomputable def pur (ρ : Matrix a a ℂ) : a × a → ℂ := fun p => CFC.sqrt ρ p.2 p.1

/-- reshape of a vector on `r × a` into an `a × r` matrix -/
def resh {r : Type} (ψ : r × a → ℂ) : Matrix a r ℂ := fun i j => ψ (j, i)

lemma isPurification_iff {r : Type} [Fintype r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ) :
    IsPurification ψ ρ ↔ resh ψ * (resh ψ)ᴴ = ρ := by
  unfold IsPurification
  constructor
  · intro h
    rw [← h]
    ext i j
    simp [resh, partialTraceLeft, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  · intro h
    rw [← h]
    ext i j
    simp [resh, partialTraceLeft, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]

lemma pur_isPurification (ρ : Matrix a a ℂ) (hρ : ρ.PosSemidef) : IsPurification (pur ρ) ρ := by
  rw [isPurification_iff]
  have h1 : resh (pur ρ) = CFC.sqrt ρ := by
    ext i j; rfl
  rw [h1, sqrt_conjTranspose, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]

lemma resh_kron {r : Type} [Fintype r] [DecidableEq r] (ψ : r × a → ℂ) (U : Matrix r r ℂ) :
    resh ((U ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ ψ) = resh ψ * Uᵀ := by
  ext i j
  simp [resh, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_comm]

lemma pur_unitary {r : Type} [Fintype r] [DecidableEq r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ)
    (h : IsPurification ψ ρ) (U : Matrix r r ℂ) (hU : U ∈ unitaryGroup r ℂ) :
    IsPurification ((U ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ ψ) ρ := by
  rw [isPurification_iff] at h ⊢
  rw [resh_kron, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ]
  have hUT : Uᵀ * (Uᵀ)ᴴ = 1 := by
    have h2 : Uᵀ ∈ unitaryGroup r ℂ := Matrix.transpose_mem_unitaryGroup_iff.mpr hU
    exact Matrix.mem_unitaryGroup_iff.mp h2
  rw [hUT, Matrix.one_mul, h]

lemma pur_smul {r : Type} [Fintype r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ)
    (h : IsPurification ψ ρ) (c : ℂ) (hc : ‖c‖ = 1) : IsPurification (c • ψ) ρ := by
  rw [isPurification_iff] at h ⊢
  have : resh (c • ψ) = c • resh ψ := by ext i j; rfl
  rw [this, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
  have hc' : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  rw [hc', one_smul]

lemma pur_norm {r : Type} [Fintype r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ)
    (h : IsPurification ψ ρ) : star ψ ⬝ᵥ ψ = ρ.trace := by
  rw [isPurification_iff] at h
  rw [← h]
  simp [resh, dotProduct, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, mul_comm]
  exact Finset.sum_comm


lemma rf_ge {r : Type} [Fintype r] [DecidableEq r] (ρ σ : Matrix a a ℂ)
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (φ ψ : r × a → ℂ) (hφ : IsPurification φ ρ) (hψ : IsPurification ψ σ) :
    ‖star φ ⬝ᵥ ψ‖ ≤ traceNorm (CFC.sqrt ρ * CFC.sqrt σ) := by
  have hG := WildeQIT.Gentle.theorem_9_2_1 ρ σ hρ hσ φ ψ hφ hψ
  have h := hG.2 (show ‖star φ ⬝ᵥ (((1 : Matrix r r ℂ) ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ ψ)‖ ^ 2 ∈ _ from
    ⟨1, one_mem _, rfl⟩)
  rw [one_kronecker_one, one_mulVec] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (traceNorm_nonneg' _) two_ne_zero).mp h

lemma rf_attained {r : Type} [Fintype r] [DecidableEq r] (ρ σ : Matrix a a ℂ)
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (φ ψ : r × a → ℂ) (hφ : IsPurification φ ρ) (hψ : IsPurification ψ σ) :
    ∃ ψ' : r × a → ℂ, IsPurification ψ' σ ∧
      star φ ⬝ᵥ ψ' = ((traceNorm (CFC.sqrt ρ * CFC.sqrt σ) : ℝ) : ℂ) := by
  obtain ⟨U, hU, hx⟩ := (WildeQIT.Gentle.theorem_9_2_1 ρ σ hρ hσ φ ψ hφ hψ).1
  set ψ0 := (U ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ ψ with hψ0def
  have hψ0 : IsPurification ψ0 σ := pur_unitary ψ σ hψ U hU
  have hn : ‖star φ ⬝ᵥ ψ0‖ = traceNorm (CFC.sqrt ρ * CFC.sqrt σ) := by
    have := (pow_left_inj₀ (traceNorm_nonneg' _) (norm_nonneg _) two_ne_zero).mp hx
    exact this.symm
  set w := star φ ⬝ᵥ ψ0 with hwdef
  by_cases hw : w = 0
  · refine ⟨ψ0, hψ0, ?_⟩
    rw [← hn, ← hwdef, hw]; simp
  · have hwn : (‖w‖ : ℂ) ≠ 0 := by
      simpa using hw
    refine ⟨(star w / (‖w‖ : ℂ)) • ψ0, pur_smul _ _ hψ0 _ ?_, ?_⟩
    · rw [norm_div, norm_star]; simp [hw]
    · rw [dotProduct_smul, smul_eq_mul, ← hwdef, ← hn]
      rw [div_mul_eq_mul_div, mul_comm (star w) w, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      field_simp
      push_cast; ring

lemma dens_norm {r : Type} [Fintype r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ)
    (hρ : IsDensityOperator ρ) (h : IsPurification ψ ρ) : star ψ ⬝ᵥ ψ = 1 := by
  rw [pur_norm ψ ρ h, hρ.2]

lemma rf_le_one (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    traceNorm (CFC.sqrt ρ * CFC.sqrt σ) ≤ 1 := by
  obtain ⟨ψ', hψ', he⟩ := rf_attained ρ σ hρ hσ (pur ρ) (pur σ) (pur_isPurification ρ hρ.1)
    (pur_isPurification σ hσ.1)
  have hc := cs (pur ρ) ψ'
  rw [he, dens_norm _ _ hρ (pur_isPurification ρ hρ.1), dens_norm _ _ hσ hψ'] at hc
  simp only [Complex.one_re, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hc
  nlinarith [traceNorm_nonneg' (CFC.sqrt ρ * CFC.sqrt σ)]

lemma rf_le_symm (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    traceNorm (CFC.sqrt ρ * CFC.sqrt σ) ≤ traceNorm (CFC.sqrt σ * CFC.sqrt ρ) := by
  obtain ⟨ψ', hψ', he⟩ := rf_attained ρ σ hρ hσ (pur ρ) (pur σ) (pur_isPurification ρ hρ.1)
    (pur_isPurification σ hσ.1)
  have h := rf_ge σ ρ hσ hρ ψ' (pur ρ) hψ' (pur_isPurification ρ hρ.1)
  rw [Matrix.star_dotProduct, norm_star, he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (traceNorm_nonneg' _)] at h
  exact h

lemma rf_symm (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    traceNorm (CFC.sqrt ρ * CFC.sqrt σ) = traceNorm (CFC.sqrt σ * CFC.sqrt ρ) :=
  le_antisymm (rf_le_symm ρ σ hρ hσ) (rf_le_symm σ ρ hσ hρ)


lemma key_ineq {ι : Type} [Fintype ι] (x y z : ι → ℂ) (hx : star x ⬝ᵥ x = 1)
    (hy : star y ⬝ᵥ y = 1) (hz : star z ⬝ᵥ z = 1) :
    ‖star x ⬝ᵥ y‖ * ‖star y ⬝ᵥ z‖ -
      Real.sqrt (1 - ‖star x ⬝ᵥ y‖ ^ 2) * Real.sqrt (1 - ‖star y ⬝ᵥ z‖ ^ 2) ≤ ‖star x ⬝ᵥ z‖ := by
  set c := star y ⬝ᵥ x with hc
  set e := star y ⬝ᵥ z with he
  have hcx : star x ⬝ᵥ y = star c := by rw [hc, Matrix.star_dotProduct]
  have hzy : star z ⬝ᵥ y = star e := by rw [he, Matrix.star_dotProduct]
  set x' := x - c • y with hx'
  set z' := z - e • y with hz'
  have h1 : star x' ⬝ᵥ z' = star x ⬝ᵥ z - star c * e := by
    simp only [hx', hz', star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hy, ← he, hcx]
    ring
  have h2 : star x' ⬝ᵥ x' = 1 - star c * c := by
    simp only [hx', star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hy, hx, ← hc, hcx]
    ring
  have h3 : star z' ⬝ᵥ z' = 1 - star e * e := by
    simp only [hz', star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hy, hz, ← he, hzy]
    ring
  have hnc : ‖star x ⬝ᵥ y‖ = ‖c‖ := by rw [hcx, norm_star]
  have hsc : (star c * c).re = ‖c‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hse : (star e * e).re = ‖e‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hcs := cs x' z'
  rw [h1, h2, h3] at hcs
  simp only [Complex.sub_re, Complex.one_re, hsc, hse] at hcs
  rw [hnc]
  -- ‖⟨x,z⟩ - star c e‖ ≤ sqrt((1-‖c‖²)(1-‖e‖²))
  have he1 : ‖e‖ ^ 2 ≤ 1 := by
    have := cs y z
    rw [hy, hz] at this
    simpa [← he] using this
  have hb : ‖star x ⬝ᵥ z - star c * e‖ ≤ Real.sqrt (1 - ‖c‖ ^ 2) * Real.sqrt (1 - ‖e‖ ^ 2) := by
    rw [← Real.sqrt_mul' _ (by linarith : (0:ℝ) ≤ 1 - ‖e‖ ^ 2)]
    exact Real.le_sqrt_of_sq_le hcs
  have htri : ‖star c * e‖ ≤ ‖star x ⬝ᵥ z‖ + ‖star x ⬝ᵥ z - star c * e‖ := by
    have := norm_sub_le (star x ⬝ᵥ z) (star x ⬝ᵥ z - star c * e)
    simpa using this
  rw [norm_mul, norm_star] at htri
  linarith

lemma arccos_tri (p q s : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hs : p * q - Real.sqrt (1 - p ^ 2) * Real.sqrt (1 - q ^ 2) ≤ s) :
    Real.arccos s ≤ Real.arccos p + Real.arccos q := by
  have hα := Real.arccos_le_pi_div_two.mpr hp0
  have hβ := Real.arccos_le_pi_div_two.mpr hq0
  have hcos : Real.cos (Real.arccos p + Real.arccos q) =
      p * q - Real.sqrt (1 - p ^ 2) * Real.sqrt (1 - q ^ 2) := by
    rw [Real.cos_add, Real.cos_arccos (by linarith) hp1, Real.cos_arccos (by linarith) hq1,
      Real.sin_arccos, Real.sin_arccos]
  calc Real.arccos s ≤ Real.arccos (Real.cos (Real.arccos p + Real.arccos q)) :=
        Real.arccos_le_arccos (by rw [hcos]; exact hs)
    _ = Real.arccos p + Real.arccos q :=
        Real.arccos_cos (add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)) (by linarith)

lemma buresAngle_eq (ρ σ : Matrix a a ℂ) :
    PlanckThermal.buresAngle ρ σ = Real.arccos (traceNorm (CFC.sqrt ρ * CFC.sqrt σ)) := by
  unfold PlanckThermal.buresAngle WildeQIT.fidelity WildeQIT.rootFidelity
  rw [Real.sqrt_sq (traceNorm_nonneg' _)]

lemma buresAngle_symm (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) : PlanckThermal.buresAngle ρ σ = PlanckThermal.buresAngle σ ρ := by
  rw [buresAngle_eq, buresAngle_eq, rf_symm ρ σ hρ hσ]

lemma buresAngle_triangle (ρ σ κ : Matrix a a ℂ) (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (hκ : IsDensityOperator κ) :
    PlanckThermal.buresAngle ρ κ ≤ PlanckThermal.buresAngle ρ σ + PlanckThermal.buresAngle σ κ := by
  have pσ := pur_isPurification σ hσ.1
  obtain ⟨ψρ, hψρ, hρe⟩ := rf_attained σ ρ hσ hρ (pur σ) (pur ρ) pσ (pur_isPurification ρ hρ.1)
  obtain ⟨ψκ, hψκ, hκe⟩ := rf_attained σ κ hσ hκ (pur σ) (pur κ) pσ (pur_isPurification κ hκ.1)
  have key := key_ineq ψρ (pur σ) ψκ (dens_norm _ _ hρ hψρ) (dens_norm _ _ hσ pσ)
    (dens_norm _ _ hκ hψκ)
  have h1 : ‖star ψρ ⬝ᵥ pur σ‖ = traceNorm (CFC.sqrt σ * CFC.sqrt ρ) := by
    rw [Matrix.star_dotProduct, norm_star, hρe, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (traceNorm_nonneg' _)]
  have h2 : ‖star (pur σ) ⬝ᵥ ψκ‖ = traceNorm (CFC.sqrt σ * CFC.sqrt κ) := by
    rw [hκe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (traceNorm_nonneg' _)]
  have h3 : ‖star ψρ ⬝ᵥ ψκ‖ ≤ traceNorm (CFC.sqrt ρ * CFC.sqrt κ) :=
    rf_ge ρ κ hρ hκ ψρ ψκ hψρ hψκ
  rw [h1, h2] at key
  have hA := arccos_tri _ _ _ (traceNorm_nonneg' _) (rf_le_one _ _ hσ hρ) (traceNorm_nonneg' _)
    (rf_le_one _ _ hσ hκ) key
  rw [buresAngle_eq, buresAngle_eq, buresAngle_eq, rf_symm ρ σ hρ hσ]
  calc Real.arccos (traceNorm (CFC.sqrt ρ * CFC.sqrt κ))
      ≤ Real.arccos ‖star ψρ ⬝ᵥ ψκ‖ := Real.arccos_le_arccos h3
    _ ≤ _ := hA


lemma rf_self (ρ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) :
    traceNorm (CFC.sqrt ρ * CFC.sqrt ρ) = 1 := by
  rw [CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg]
  unfold WildeQIT.traceNorm
  have hH : ρᴴ = ρ := hρ.1.isHermitian.eq
  rw [hH, CFC.sqrt_mul_self ρ hρ.1.nonneg, hρ.2]
  simp

lemma rf_eq_one_imp (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (h : traceNorm (CFC.sqrt ρ * CFC.sqrt σ) = 1) : ρ = σ := by
  have pρ := pur_isPurification ρ hρ.1
  obtain ⟨ψ', hψ', he⟩ := rf_attained ρ σ hρ hσ (pur ρ) (pur σ) pρ (pur_isPurification σ hσ.1)
  rw [h] at he
  have n1 := dens_norm _ _ hρ pρ
  have n2 := dens_norm _ _ hσ hψ'
  have he' : star ψ' ⬝ᵥ pur ρ = 1 := by
    rw [show star ψ' ⬝ᵥ pur ρ = star (star (pur ρ) ⬝ᵥ ψ') by
      rw [Matrix.star_dotProduct], he]
    simp
  have hz : star (pur ρ - ψ') ⬝ᵥ (pur ρ - ψ') = 0 := by
    simp only [star_sub, sub_dotProduct, dotProduct_sub, n1, n2, he, he']
    simp only [Complex.ofReal_one]
    ring
  have heq : pur ρ = ψ' := sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hz)
  rw [isPurification_iff] at pρ hψ'
  rw [← pρ, ← hψ', heq]

lemma rf_eq_one_iff (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    1 ≤ traceNorm (CFC.sqrt ρ * CFC.sqrt σ) ↔ ρ = σ := by
  constructor
  · intro h
    exact rf_eq_one_imp ρ σ hρ hσ (le_antisymm (rf_le_one ρ σ hρ hσ) h)
  · rintro rfl
    rw [rf_self ρ hρ]

lemma buresDist_eq (ρ σ : Matrix a a ℂ) :
    PlanckThermal.buresDist ρ σ = Real.sqrt (2 * (1 - traceNorm (CFC.sqrt ρ * CFC.sqrt σ))) := by
  unfold PlanckThermal.buresDist WildeQIT.fidelity WildeQIT.rootFidelity
  rw [Real.sqrt_sq (traceNorm_nonneg' _)]


lemma sin_mul_le (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Real.pi) :
    x * Real.sin y ≤ y * Real.sin x := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have h := hc.2 (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_refl 0, Real.pi_pos.le⟩)
    (show y ∈ Set.Icc 0 Real.pi from ⟨hy0.le, hy⟩)
    (show (0 : ℝ) ≤ 1 - x / y by rw [sub_nonneg, div_le_one hy0]; exact hxy)
    (show (0 : ℝ) ≤ x / y by positivity) (show 1 - x / y + x / y = 1 by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at h
  rw [div_mul_cancel₀ x hy0.ne'] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hy0] at h
  linarith

lemma convexOn_arccos_sq : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => Real.arccos x ^ 2) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
  · exact (Real.continuous_arccos.pow 2).continuousOn
  · rw [interior_Icc]
    intro x hx
    exact ((Real.hasDerivAt_arccos (by linarith [hx.1]) (by linarith [hx.2])).pow 2
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (fun x => Real.arccos x ^ 2) x =
        -(2 * Real.arccos x / Real.sqrt (1 - x ^ 2)) := by
      intro x hx
      have := (Real.hasDerivAt_arccos (x := x) (by linarith [hx.1]) (by linarith [hx.2])).pow 2
      rw [show (fun x => Real.arccos x ^ 2) = Real.arccos ^ 2 from rfl, this.deriv]
      field_simp
      ring
    intro x hx y hy hxy
    rw [hd x hx, hd y hy, neg_le_neg_iff, ← Real.sin_arccos, ← Real.sin_arccos]
    have hAB : Real.arccos y ≤ Real.arccos x := Real.arccos_le_arccos hxy
    have hA0 : 0 < Real.arccos y := Real.arccos_pos.mpr hy.2
    have hB0 : 0 < Real.arccos x := Real.arccos_pos.mpr hx.2
    have hBpi : Real.arccos x ≤ Real.pi := Real.arccos_le_pi x
    have hApi2 : Real.arccos y ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hy.1.le
    have hBpi2 : Real.arccos x ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hx.1.le
    have hsA : 0 < Real.sin (Real.arccos y) :=
      Real.sin_pos_of_pos_of_lt_pi hA0 (by linarith [Real.pi_pos])
    have hsB : 0 < Real.sin (Real.arccos x) :=
      Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith [Real.pi_pos])
    rw [div_le_div_iff₀ hsA hsB]
    have := sin_mul_le _ _ hA0 hAB hBpi
    linarith

/-- Two purifications glued on the reference system `Bool × a` with weights `√s`, `√t`. -/
noncomputable def glue (s t : ℝ) (φ₁ φ₂ : a × a → ℂ) : (Bool × a) × a → ℂ :=
  fun p => if p.1.1 then ((Real.sqrt s : ℝ) : ℂ) * φ₁ (p.1.2, p.2)
    else ((Real.sqrt t : ℝ) : ℂ) * φ₂ (p.1.2, p.2)

lemma glue_pur (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (φ₁ φ₂ : a × a → ℂ) (ρ₁ ρ₂ : Matrix a a ℂ)
    (h₁ : IsPurification φ₁ ρ₁) (h₂ : IsPurification φ₂ ρ₂) :
    IsPurification (glue s t φ₁ φ₂) ((s : ℂ) • ρ₁ + (t : ℂ) • ρ₂) := by
  rw [isPurification_iff] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  have hs' : ((Real.sqrt s : ℝ) : ℂ) * star ((Real.sqrt s : ℝ) : ℂ) = (s : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hs]
  have ht' : ((Real.sqrt t : ℝ) : ℂ) * star ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  ext i j
  simp only [resh, glue, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, star_mul']
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hs']
    ring
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [← ht']
    ring

lemma glue_inner (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (φ₁ φ₂ ψ₁ ψ₂ : a × a → ℂ) :
    star (glue s t φ₁ φ₂) ⬝ᵥ glue s t ψ₁ ψ₂ =
      (s : ℂ) * (star φ₁ ⬝ᵥ ψ₁) + (t : ℂ) * (star φ₂ ⬝ᵥ ψ₂) := by
  have hs' : star ((Real.sqrt s : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) = (s : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hs]
  have ht' : star ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  simp only [dotProduct, glue, Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_bool, if_true,
    Bool.false_eq_true, if_false, star_mul', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← hs']
    ring
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← ht']
    ring

lemma mix_density (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (ρ₁ ρ₂ : Matrix a a ℂ)
    (h₁ : IsDensityOperator ρ₁) (h₂ : IsDensityOperator ρ₂) :
    IsDensityOperator ((s : ℂ) • ρ₁ + (t : ℂ) • ρ₂) := by
  refine ⟨(h₁.1.smul (by exact_mod_cast hs)).add (h₂.1.smul (by exact_mod_cast ht)), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h₁.2, h₂.2, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hst, Complex.ofReal_one]

lemma rf_concave (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (ρ₁ ρ₂ σ₁ σ₂ : Matrix a a ℂ) (dρ₁ : IsDensityOperator ρ₁) (dρ₂ : IsDensityOperator ρ₂)
    (dσ₁ : IsDensityOperator σ₁) (dσ₂ : IsDensityOperator σ₂) :
    s * traceNorm (CFC.sqrt ρ₁ * CFC.sqrt σ₁) + t * traceNorm (CFC.sqrt ρ₂ * CFC.sqrt σ₂) ≤
      traceNorm (CFC.sqrt ((s : ℂ) • ρ₁ + (t : ℂ) • ρ₂) *
        CFC.sqrt ((s : ℂ) • σ₁ + (t : ℂ) • σ₂)) := by
  have p₁ := pur_isPurification ρ₁ dρ₁.1
  have p₂ := pur_isPurification ρ₂ dρ₂.1
  obtain ⟨ψ₁, hψ₁, he₁⟩ := rf_attained ρ₁ σ₁ dρ₁ dσ₁ (pur ρ₁) (pur σ₁) p₁
    (pur_isPurification σ₁ dσ₁.1)
  obtain ⟨ψ₂, hψ₂, he₂⟩ := rf_attained ρ₂ σ₂ dρ₂ dσ₂ (pur ρ₂) (pur σ₂) p₂
    (pur_isPurification σ₂ dσ₂.1)
  have hP := glue_pur s t hs ht (pur ρ₁) (pur ρ₂) ρ₁ ρ₂ p₁ p₂
  have hQ := glue_pur s t hs ht ψ₁ ψ₂ σ₁ σ₂ hψ₁ hψ₂
  have hg := rf_ge _ _ (mix_density s t hs ht hst ρ₁ ρ₂ dρ₁ dρ₂)
    (mix_density s t hs ht hst σ₁ σ₂ dσ₁ dσ₂) _ _ hP hQ
  rw [glue_inner s t hs ht, he₁, he₂, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at hg
  calc s * traceNorm (CFC.sqrt ρ₁ * CFC.sqrt σ₁) + t * traceNorm (CFC.sqrt ρ₂ * CFC.sqrt σ₂)
      ≤ |s * traceNorm (CFC.sqrt ρ₁ * CFC.sqrt σ₁) + t * traceNorm (CFC.sqrt ρ₂ * CFC.sqrt σ₂)| :=
        le_abs_self _
    _ ≤ _ := hg

end A5Bures

open PlanckThermal in
theorem solution {d : Type} [Fintype d] [DecidableEq d]
    (ρ₁ ρ₂ σ₁ σ₂ : Matrix d d ℂ) (hρ₁ : IsDensity ρ₁) (hρ₂ : IsDensity ρ₂)
    (hσ₁ : IsDensity σ₁) (hσ₂ : IsDensity σ₂) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    buresDist ((lam : ℂ) • ρ₁ + ((1 - lam : ℝ) : ℂ) • ρ₂) ((lam : ℂ) • σ₁ + ((1 - lam : ℝ) : ℂ) • σ₂) ^ 2
        ≤ lam * buresDist ρ₁ σ₁ ^ 2 + (1 - lam) * buresDist ρ₂ σ₂ ^ 2 ∧
    buresAngle ((lam : ℂ) • ρ₁ + ((1 - lam : ℝ) : ℂ) • ρ₂) ((lam : ℂ) • σ₁ + ((1 - lam : ℝ) : ℂ) • σ₂) ^ 2
        ≤ lam * buresAngle ρ₁ σ₁ ^ 2 + (1 - lam) * buresAngle ρ₂ σ₂ ^ 2 := by
  have dρ₁ : WildeQIT.IsDensityOperator ρ₁ := ⟨hρ₁.1, hρ₁.2⟩
  have dρ₂ : WildeQIT.IsDensityOperator ρ₂ := ⟨hρ₂.1, hρ₂.2⟩
  have dσ₁ : WildeQIT.IsDensityOperator σ₁ := ⟨hσ₁.1, hσ₁.2⟩
  have dσ₂ : WildeQIT.IsDensityOperator σ₂ := ⟨hσ₂.1, hσ₂.2⟩
  have ht : 0 ≤ 1 - lam := by linarith
  have hst : lam + (1 - lam) = 1 := by ring
  have hc := A5Bures.rf_concave lam (1 - lam) hl0 ht hst ρ₁ ρ₂ σ₁ σ₂ dρ₁ dρ₂ dσ₁ dσ₂
  have dmρ := A5Bures.mix_density lam (1 - lam) hl0 ht hst ρ₁ ρ₂ dρ₁ dρ₂
  have dmσ := A5Bures.mix_density lam (1 - lam) hl0 ht hst σ₁ σ₂ dσ₁ dσ₂
  have r1 := A5Bures.rf_le_one ρ₁ σ₁ dρ₁ dσ₁
  have r2 := A5Bures.rf_le_one ρ₂ σ₂ dρ₂ dσ₂
  have rm := A5Bures.rf_le_one _ _ dmρ dmσ
  have n1 := A5Bures.traceNorm_nonneg' (CFC.sqrt ρ₁ * CFC.sqrt σ₁)
  have n2 := A5Bures.traceNorm_nonneg' (CFC.sqrt ρ₂ * CFC.sqrt σ₂)
  constructor
  · rw [A5Bures.buresDist_eq, A5Bures.buresDist_eq, A5Bures.buresDist_eq,
      Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    nlinarith
  · rw [A5Bures.buresAngle_eq, A5Bures.buresAngle_eq, A5Bures.buresAngle_eq]
    set f₁ := WildeQIT.traceNorm (CFC.sqrt ρ₁ * CFC.sqrt σ₁)
    set f₂ := WildeQIT.traceNorm (CFC.sqrt ρ₂ * CFC.sqrt σ₂)
    set fm := WildeQIT.traceNorm (CFC.sqrt ((lam : ℂ) • ρ₁ + ((1 - lam : ℝ) : ℂ) • ρ₂) *
      CFC.sqrt ((lam : ℂ) • σ₁ + ((1 - lam : ℝ) : ℂ) • σ₂))
    have h1 : Real.arccos fm ≤ Real.arccos (lam * f₁ + (1 - lam) * f₂) := Real.arccos_le_arccos hc
    have h1' : Real.arccos fm ^ 2 ≤ Real.arccos (lam * f₁ + (1 - lam) * f₂) ^ 2 :=
      pow_le_pow_left₀ (Real.arccos_nonneg _) h1 2
    have h2 := A5Bures.convexOn_arccos_sq.2 (show f₁ ∈ Set.Icc (0 : ℝ) 1 from ⟨n1, r1⟩)
      (show f₂ ∈ Set.Icc (0 : ℝ) 1 from ⟨n2, r2⟩) hl0 ht hst
    simp only [smul_eq_mul] at h2
    linarith
