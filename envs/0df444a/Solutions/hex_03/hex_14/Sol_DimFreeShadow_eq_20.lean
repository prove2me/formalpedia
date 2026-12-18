-- Prove2me | solution 1 for DimFreeShadow.eq_20
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:20:15.205502+00:00
-- url     : https://prove2.me/submissions/135db595-c33f-4b4c-9c04-7200944c3773

import Mathlib
import Definitions.hex_17.hex_00.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_b5.hex_a7.Def_DimFreeShadow_recoveryEffect
import Definitions.hex_21.hex_2b.Def_DimFreeShadow_outputKernel
import Definitions.hex_61.hex_64.Def_DimFreeShadow_labelRecovery

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open MeasureTheory Filter Topology Matrix
open scoped ComplexOrder MatrixOrder
open DimFreeShadow
open ShadowTomography.UpperBound (tensorPow)
open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

namespace L41

theorem betaZero_exp (u : ℝ) :
    betaZero u = Real.pi * Real.exp (Real.pi * u) / (Real.exp (Real.pi * u) + 1) ^ 2 := by
  unfold betaZero
  rw [Real.cosh_eq]
  have he : 0 < Real.exp (Real.pi * u) := Real.exp_pos _
  have hne : Real.exp (-(Real.pi * u)) = (Real.exp (Real.pi * u))⁻¹ := by rw [Real.exp_neg]
  rw [hne]
  field_simp
  ring

theorem betaZero_nonneg (u : ℝ) : 0 ≤ betaZero u := by
  unfold betaZero
  have := Real.one_le_cosh (Real.pi * u)
  have hpi := Real.pi_pos
  positivity

theorem betaZero_neg (u : ℝ) : betaZero (-u) = betaZero u := by
  unfold betaZero
  rw [mul_neg, Real.cosh_neg]

theorem betaZero_le (u : ℝ) : betaZero u ≤ Real.pi / 2 * (1 + u ^ 2)⁻¹ := by
  unfold betaZero
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  -- e^{|x|} ≥ (1 + |x|/2)^2
  set x := Real.pi * u with hx
  have h1 : (1 + |x| / 2) ^ 2 ≤ Real.exp |x| := by
    have := Real.add_one_le_exp (|x| / 2)
    have h0 : 0 ≤ 1 + |x| / 2 := by positivity
    calc (1 + |x| / 2) ^ 2 ≤ Real.exp (|x| / 2) ^ 2 := by
          apply pow_le_pow_left₀ h0; linarith
      _ = Real.exp |x| := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-x)]
    · rw [h]; linarith [Real.exp_pos x]
  have hcosh : 2 * (Real.cosh x + 1) ≥ 2 * (1 + u ^ 2) := by
    rw [Real.cosh_eq]
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hp2 : Real.pi ^ 2 ≥ 9 := by nlinarith
    have : x ^ 2 ≥ 9 * u ^ 2 := by
      rw [hx, mul_pow]; exact mul_le_mul_of_nonneg_right hp2 (sq_nonneg u)
    nlinarith [abs_nonneg x]
  have hpos : 0 < 2 * (1 + u ^ 2) := by positivity
  rw [div_eq_mul_inv, show Real.pi / 2 * (1 + u ^ 2)⁻¹ = Real.pi * (2 * (1 + u ^ 2))⁻¹ by
    field_simp]
  apply mul_le_mul_of_nonneg_left _ hpi.le
  exact inv_anti₀ hpos hcosh

theorem betaZero_continuous : Continuous betaZero := by
  unfold betaZero
  apply Continuous.div continuous_const (by fun_prop)
  intro u
  have := Real.one_le_cosh (Real.pi * u)
  linarith

theorem betaZero_integrable : Integrable betaZero := by
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (Real.pi / 2))
    betaZero_continuous.aestronglyMeasurable (ae_of_all _ (fun u => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (betaZero_nonneg u)]
  exact betaZero_le u

theorem integral_betaZero : ∫ u, betaZero u = 1 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u : ℝ => -(Real.exp (Real.pi * u) + 1)⁻¹) (betaZero u) u := by
    intro u
    have hne : Real.exp (Real.pi * u) + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (Real.pi * u) + 1)
        (Real.exp (Real.pi * u) * Real.pi) u := by
      have := ((hasDerivAt_id u).const_mul Real.pi).exp
      simpa using this.add_const 1
    have h2 := (h1.inv hne).neg
    refine h2.congr_deriv ?_
    rw [betaZero_exp]
    field_simp
  have hbot : Tendsto (fun u : ℝ => -(Real.exp (Real.pi * u) + 1)⁻¹) atBot (𝓝 (-1)) := by
    have h : Tendsto (fun u : ℝ => Real.exp (Real.pi * u)) atBot (𝓝 0) := by
      have hlin : Tendsto (fun u : ℝ => Real.pi * u) atBot atBot :=
        Tendsto.const_mul_atBot Real.pi_pos tendsto_id
      exact Real.tendsto_exp_atBot.comp hlin
    have := ((h.add_const 1).inv₀ (by norm_num)).neg
    simpa using this
  have htop : Tendsto (fun u : ℝ => -(Real.exp (Real.pi * u) + 1)⁻¹) atTop (𝓝 0) := by
    have hlin : Tendsto (fun u : ℝ => Real.pi * u) atTop atTop :=
      Tendsto.const_mul_atTop Real.pi_pos tendsto_id
    have h : Tendsto (fun u : ℝ => Real.exp (Real.pi * u) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (Real.tendsto_exp_atTop.comp hlin)
    simpa using (tendsto_inv_atTop_zero.comp h).neg
  rw [integral_of_hasDerivAt_of_tendsto hderiv betaZero_integrable hbot htop]
  norm_num


section Spec
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The scalar function of `supportPow`. -/
noncomputable def gz (z : ℂ) (x : ℝ) : ℂ := if x = 0 then 0 else Complex.exp (z * (Real.log x : ℂ))

theorem supportPow_spec (B : Matrix ι ι ℂ) (hB : B.IsHermitian) (z : ℂ) :
    WildeQIT.Recover.supportPow B z = (hB.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => gz z (hB.eigenvalues i)) * (hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  unfold WildeQIT.Recover.supportPow WildeQIT.Recover.spectralFun
  rw [dif_pos hB]
  rfl

theorem supportProj_spec (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    WildeQIT.Recover.supportProj B = (hB.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => if hB.eigenvalues i = 0 then (0 : ℂ) else 1) *
      (hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  unfold WildeQIT.Recover.supportProj WildeQIT.Recover.spectralFun
  rw [dif_pos hB]

theorem self_spec (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    B = (hB.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => ((hB.eigenvalues i : ℝ) : ℂ)) * (hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  conv_lhs => rw [hB.spectral_theorem]
  rfl

theorem U_star_mul (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hB.eigenvectorUnitary : Matrix ι ι ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _

theorem U_mul_star (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix ι ι ℂ) * (hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _

/-- The two half-powers. -/
noncomputable def zL (u : ℝ) : ℂ := -(1 + (u : ℂ) * Complex.I) / 2
noncomputable def zR (u : ℝ) : ℂ := -(1 - (u : ℂ) * Complex.I) / 2

theorem zL_neg (u : ℝ) : zL (-u) = zR u := by
  unfold zL zR; push_cast; ring

theorem gz_conj (u x : ℝ) : star (gz (zL u) x) = gz (zR u) x := by
  unfold gz
  split_ifs
  · simp
  · rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    unfold zL zR
    rw [map_div₀, map_neg, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat]
    ring

theorem gz_prod (u x : ℝ) (hx : 0 ≤ x) :
    gz (zL u) x * ((x : ℝ) : ℂ) * gz (zR u) x = if x = 0 then 0 else 1 := by
  unfold gz
  split_ifs with h
  · simp
  · have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    rw [mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]
    have : zL u * (Real.log x : ℂ) + zR u * (Real.log x : ℂ) = -(Real.log x : ℂ) := by
      unfold zL zR; ring
    rw [this]
    rw [show ((x : ℝ) : ℂ) = Complex.exp (Real.log x : ℂ) by
      rw [← Complex.ofReal_exp, Real.exp_log hx']]
    rw [← Complex.exp_add]
    simp

theorem norm_gz (z : ℂ) (x : ℝ) : ‖gz z x‖ ≤ Real.exp (z.re * Real.log x) := by
  unfold gz
  split_ifs
  · simp; exact (Real.exp_pos _).le
  · rw [Complex.norm_exp]
    apply le_of_eq
    congr 1
    simp

theorem gz_continuous (x : ℝ) : Continuous (fun u : ℝ => gz (zL u) x) := by
  unfold gz zL
  split_ifs
  · exact continuous_const
  · fun_prop

theorem gzR_continuous (x : ℝ) : Continuous (fun u : ℝ => gz (zR u) x) := by
  unfold gz zR
  split_ifs
  · exact continuous_const
  · fun_prop

theorem conj_apply' (U M : Matrix ι ι ℂ) (a b : ι) :
    (U * M * Uᴴ) a b = ∑ k, ∑ l, U a k * M k l * star (U b l) := by
  simp only [mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Entry formula for the recovery integrand. -/
theorem integrand_apply (B X : Matrix ι ι ℂ) (hB : B.IsHermitian) (u : ℝ) (a b : ι) :
    (WildeQIT.Recover.supportPow B (zL u) * X * WildeQIT.Recover.supportPow B (zR u)) a b =
      ∑ k, ∑ l, ((hB.eigenvectorUnitary : Matrix ι ι ℂ) a k *
        ((hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * X * (hB.eigenvectorUnitary : Matrix ι ι ℂ)) k l *
        star ((hB.eigenvectorUnitary : Matrix ι ι ℂ) b l)) *
        (gz (zL u) (hB.eigenvalues k) * gz (zR u) (hB.eigenvalues l)) := by
  set U : Matrix ι ι ℂ := (hB.eigenvectorUnitary : Matrix ι ι ℂ)
  set d1 : ι → ℂ := fun k => gz (zL u) (hB.eigenvalues k)
  set d2 : ι → ℂ := fun k => gz (zR u) (hB.eigenvalues k)
  set Y := Uᴴ * X * U
  rw [supportPow_spec B hB, supportPow_spec B hB]
  have e : U * diagonal d1 * Uᴴ * X * (U * diagonal d2 * Uᴴ) =
      U * (diagonal d1 * Y * diagonal d2) * Uᴴ := by
    simp only [Y, Matrix.mul_assoc]
  rw [e, conj_apply']
  have hD : ∀ k l, (diagonal d1 * Y * diagonal d2) k l = d1 k * Y k l * d2 l := by
    intro k l; rw [mul_diagonal, diagonal_mul]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [hD]
  simp only [d1, d2]
  ring

theorem integrable_integrand (B X : Matrix ι ι ℂ) (hB : B.IsHermitian) (a b : ι) :
    Integrable (fun u : ℝ => (betaZero u : ℂ) *
      (WildeQIT.Recover.supportPow B (zL u) * X * WildeQIT.Recover.supportPow B (zR u)) a b) := by
  simp_rw [integrand_apply B X hB, Finset.mul_sum]
  refine integrable_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => ?_))
  have hc : Continuous (fun u : ℝ => gz (zL u) (hB.eigenvalues k) * gz (zR u) (hB.eigenvalues l)) :=
    (gz_continuous _).mul (gzR_continuous _)
  have hbound : ∀ u : ℝ, ‖gz (zL u) (hB.eigenvalues k) * gz (zR u) (hB.eigenvalues l)‖ ≤
      Real.exp ((-1 / 2) * Real.log (hB.eigenvalues k)) * Real.exp ((-1 / 2) * Real.log (hB.eigenvalues l)) := by
    intro u
    rw [norm_mul]
    have h1 := norm_gz (zL u) (hB.eigenvalues k)
    have h2 := norm_gz (zR u) (hB.eigenvalues l)
    have e1 : (zL u).re = -1 / 2 := by unfold zL; simp
    have e2 : (zR u).re = -1 / 2 := by unfold zR; simp
    rw [e1] at h1; rw [e2] at h2
    exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
  have hβ : Integrable (fun u : ℝ => (betaZero u : ℂ)) := betaZero_integrable.ofReal
  have := (hβ.bdd_mul (c := Real.exp ((-1 / 2) * Real.log (hB.eigenvalues k)) *
      Real.exp ((-1 / 2) * Real.log (hB.eigenvalues l))) hc.aestronglyMeasurable
    (ae_of_all _ hbound)).const_mul ((hB.eigenvectorUnitary : Matrix ι ι ℂ) a k *
        ((hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * X * (hB.eigenvectorUnitary : Matrix ι ι ℂ)) k l *
        star ((hB.eigenvectorUnitary : Matrix ι ι ℂ) b l))
  refine this.congr (ae_of_all _ (fun u => ?_))
  simp only
  ring

end Spec

section Rint
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem supportPow_R_eq (B : Matrix ι ι ℂ) (hB : B.IsHermitian) (u : ℝ) :
    WildeQIT.Recover.supportPow B (zR u) = (WildeQIT.Recover.supportPow B (zL u))ᴴ := by
  rw [supportPow_spec B hB, supportPow_spec B hB]
  have hd : diagonal (fun i => gz (zR u) (hB.eigenvalues i)) =
      (diagonal (fun i => gz (zL u) (hB.eigenvalues i)))ᴴ := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    rw [Pi.star_apply, gz_conj]
  rw [hd, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem sandwich (B : Matrix ι ι ℂ) (hB : B.PosSemidef) (u : ℝ) :
    WildeQIT.Recover.supportPow B (zL u) * B * WildeQIT.Recover.supportPow B (zR u) =
      WildeQIT.Recover.supportProj B := by
  have hH := hB.isHermitian
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  rw [supportPow_spec B hH, supportPow_spec B hH, supportProj_spec B hH]
  conv_lhs => arg 1; arg 2; rw [self_spec B hH]
  rw [show U * diagonal (fun i => gz (zL u) (hH.eigenvalues i)) * Uᴴ *
      (U * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ) *
      (U * diagonal (fun i => gz (zR u) (hH.eigenvalues i)) * Uᴴ) =
      U * (diagonal (fun i => gz (zL u) (hH.eigenvalues i)) * (Uᴴ * U) *
        diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * U) *
        diagonal (fun i => gz (zR u) (hH.eigenvalues i))) * Uᴴ by simp only [Matrix.mul_assoc]]
  rw [U_star_mul B hH, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal]
  have hf : (fun i => gz (zL u) (hH.eigenvalues i) * ((hH.eigenvalues i : ℝ) : ℂ) *
      gz (zR u) (hH.eigenvalues i)) = fun i => if hH.eigenvalues i = 0 then (0 : ℂ) else 1 := by
    funext i
    exact gz_prod u _ (hB.eigenvalues_nonneg i)
  rw [hf]

theorem sandwich' (B : Matrix ι ι ℂ) (hB : B.PosSemidef) (u : ℝ) :
    WildeQIT.Recover.supportPow B (zR u) * B * WildeQIT.Recover.supportPow B (zL u) =
      WildeQIT.Recover.supportProj B := by
  have h := sandwich B hB (-u)
  rw [zL_neg] at h
  rwa [show zR (-u) = zL u by unfold zR zL; push_cast; ring] at h

/-- The integral part of the recovery effect. -/
noncomputable def Rint (B X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of (fun i j => ∫ u : ℝ, (betaZero u : ℂ) *
    (WildeQIT.Recover.supportPow B (zL u) * X * WildeQIT.Recover.supportPow B (zR u)) i j)

theorem Rint_sum {Y : Type} [Fintype Y] (B : Matrix ι ι ℂ) (hB : B.IsHermitian) (c : Y → ℂ)
    (X : Y → Matrix ι ι ℂ) : Rint B (∑ y, c y • X y) = ∑ y, c y • Rint B (X y) := by
  ext i j
  simp only [Rint, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_congr rfl (fun y _ => integral_const_mul (c y) _)]
  rw [← integral_finset_sum _ (fun y _ => (integrable_integrand B (X y) hB i j).const_mul (c y))]
  congr 1
  funext u
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  ring

theorem Rint_self (B : Matrix ι ι ℂ) (hB : B.PosSemidef) :
    Rint B B = WildeQIT.Recover.supportProj B := by
  ext i j
  simp only [Rint, Matrix.of_apply]
  simp_rw [sandwich B hB]
  rw [integral_mul_const, integral_complex_ofReal, integral_betaZero]
  simp

theorem trace_mul_eq (M Z : Matrix ι ι ℂ) : (M * Z).trace = ∑ a, ∑ b, M a b * Z b a := by
  simp [Matrix.trace, mul_apply]

theorem trace_Rint_mul (B X Z : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    (Rint B X * Z).trace = ∫ u : ℝ, (betaZero u : ℂ) *
      (WildeQIT.Recover.supportPow B (zL u) * X * WildeQIT.Recover.supportPow B (zR u) * Z).trace := by
  simp_rw [trace_mul_eq]
  simp only [Rint, Matrix.of_apply]
  have hI : ∀ a b, Integrable (fun u : ℝ => (betaZero u : ℂ) *
      ((WildeQIT.Recover.supportPow B (zL u) * X * WildeQIT.Recover.supportPow B (zR u)) a b * Z b a)) :=
    fun a b => ((integrable_integrand B X hB a b).mul_const (Z b a)).congr
      (ae_of_all _ (fun u => by simp only; ring))
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => hI a b))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_finset_sum _ (fun b _ => hI a b)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← integral_mul_const]
  congr 1; funext u
  ring

theorem Rint_posSemidef (B X : Matrix ι ι ℂ) (hB : B.IsHermitian) (hX : X.PosSemidef) :
    (Rint B X).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  have hQ : ∀ u : ℝ, (WildeQIT.Recover.supportPow B (zL u) * X *
      WildeQIT.Recover.supportPow B (zR u)).PosSemidef := by
    intro u
    rw [supportPow_R_eq B hB u]
    exact hX.mul_mul_conjTranspose_same _
  refine ⟨?_, fun v => ?_⟩
  · ext a b
    simp only [conjTranspose_apply, Rint, Matrix.of_apply]
    rw [Complex.star_def, ← integral_conj]
    congr 1; funext u
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    have := congrFun (congrFun (hQ u).isHermitian a) b
    rw [conjTranspose_apply] at this
    rw [← this]; rfl
  · have hq : star v ⬝ᵥ (Rint B X *ᵥ v) = ∫ u : ℝ, (betaZero u : ℂ) *
        (star v ⬝ᵥ ((WildeQIT.Recover.supportPow B (zL u) * X *
          WildeQIT.Recover.supportPow B (zR u)) *ᵥ v)) := by
      have htr : ∀ M : Matrix ι ι ℂ, star v ⬝ᵥ (M *ᵥ v) = (M * vecMulVec v (star v)).trace := by
        intro M
        simp only [Matrix.trace, diag_apply, mul_apply, vecMulVec_apply, dotProduct, mulVec,
          Finset.mul_sum, Pi.star_apply]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        ring
      rw [htr, trace_Rint_mul B X _ hB]
      congr 1; funext u
      rw [htr]
    rw [hq]
    have hnn : ∀ u : ℝ, 0 ≤ (betaZero u : ℂ) * (star v ⬝ᵥ ((WildeQIT.Recover.supportPow B (zL u) * X *
        WildeQIT.Recover.supportPow B (zR u)) *ᵥ v)) := fun u =>
      mul_nonneg (Complex.zero_le_real.mpr (betaZero_nonneg u))
        ((posSemidef_iff_dotProduct_mulVec.mp (hQ u)).2 v)
    have hre : ∀ u : ℝ, (betaZero u : ℂ) * (star v ⬝ᵥ ((WildeQIT.Recover.supportPow B (zL u) * X *
        WildeQIT.Recover.supportPow B (zR u)) *ᵥ v)) =
        ((((betaZero u : ℂ) * (star v ⬝ᵥ ((WildeQIT.Recover.supportPow B (zL u) * X *
          WildeQIT.Recover.supportPow B (zR u)) *ᵥ v))).re : ℝ) : ℂ) := by
      intro u
      have h := Complex.nonneg_iff.mp (hnn u)
      apply Complex.ext
      · simp
      · simp only [Complex.ofReal_im]; exact h.2.symm
    have hfun : (fun u : ℝ => (betaZero u : ℂ) * (star v ⬝ᵥ ((WildeQIT.Recover.supportPow B (zL u) * X *
        WildeQIT.Recover.supportPow B (zR u)) *ᵥ v))) = fun u : ℝ =>
        ((((betaZero u : ℂ) * (star v ⬝ᵥ ((WildeQIT.Recover.supportPow B (zL u) * X *
          WildeQIT.Recover.supportPow B (zR u)) *ᵥ v))).re : ℝ) : ℂ) := funext hre
    rw [hfun, integral_complex_ofReal]
    apply Complex.zero_le_real.mpr
    apply integral_nonneg
    intro u
    exact (Complex.nonneg_iff.mp (hnn u)).1

end Rint

section Main
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_mul_psd_nonneg (M P : Matrix ι ι ℂ) (hM : M.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ (M * P).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hB' : P = Bᴴ * B := hB
  rw [hB', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hM.mul_mul_conjTranspose_same B).trace_nonneg

theorem psd_sum {Y : Type} (s : Finset Y) (A : Y → Matrix ι ι ℂ)
    (h : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem one_sub_supportProj_psd (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (1 - WildeQIT.Recover.supportProj A).PosSemidef := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hd : (diagonal (fun i => 1 - if hA.eigenvalues i = 0 then (0 : ℂ) else 1)).PosSemidef :=
    PosSemidef.diagonal (fun i => by simp only [Pi.zero_apply]; split_ifs <;> simp)
  have e : 1 - WildeQIT.Recover.supportProj A =
      U * diagonal (fun i => 1 - if hA.eigenvalues i = 0 then (0 : ℂ) else 1) * Uᴴ := by
    rw [supportProj_spec A hA]
    have : diagonal (fun i => 1 - if hA.eigenvalues i = 0 then (0 : ℂ) else 1) =
        1 - diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) := by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [h, Matrix.one_apply_ne h]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, U_mul_star A hA]
  rw [e]
  exact hd.mul_mul_conjTranspose_same U

theorem supportProj_mul_self (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    WildeQIT.Recover.supportProj A * A = A := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hspec := self_spec A hA
  rw [supportProj_spec A hA]
  calc U * diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) * Uᴴ * A
      = U * diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) * Uᴴ *
          (U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ) := by
        exact congrArg (fun M => U * diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) *
          Uᴴ * M) hspec
    _ = U * (diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) * (Uᴴ * U) *
          diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
        rw [U_star_mul A hA, Matrix.mul_one, diagonal_mul_diagonal]
        have hf : (fun i => (if hA.eigenvalues i = 0 then (0 : ℂ) else 1) *
            ((hA.eigenvalues i : ℝ) : ℂ)) = (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
          funext i
          split_ifs with h
          · simp [h]
          · simp
        rw [hf]
    _ = A := hspec.symm

theorem one_sub_supportProj_mul (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (1 - WildeQIT.Recover.supportProj A) * A = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, supportProj_mul_self A hA.isHermitian, sub_self]

/-- A state dominated by `B` lives on the support of `B`. -/
theorem trace_one_sub_supportProj (B R : Matrix ι ι ℂ) (hB : B.PosSemidef) (hR : R.PosSemidef)
    (c : ℝ) (hc : 0 < c) (hle : (B - (c : ℂ) • R).PosSemidef) :
    ((1 - WildeQIT.Recover.supportProj B) * R).trace = 0 := by
  have hQ := one_sub_supportProj_psd B hB.isHermitian
  have h1 := trace_mul_psd_nonneg _ _ hQ hle
  have h2 := trace_mul_psd_nonneg _ _ hQ hR
  rw [Matrix.mul_sub, Matrix.trace_sub, one_sub_supportProj_mul B hB, Matrix.trace_zero, zero_sub,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h1
  have h1' := Complex.nonneg_iff.mp h1
  have h2' := Complex.nonneg_iff.mp h2
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at h1'
  apply Complex.ext
  · simp only [Complex.zero_re]
    have : c * ((1 - WildeQIT.Recover.supportProj B) * R).trace.re ≤ 0 := by linarith [h1'.1]
    have : ((1 - WildeQIT.Recover.supportProj B) * R).trace.re ≤ 0 := by
      by_contra hcon; push_neg at hcon; nlinarith
    linarith [h2'.1]
  · simp only [Complex.zero_im]; exact h2'.2.symm

end Main

section Tensor
variable {d : Type} [Fintype d] [DecidableEq d] {T : ℕ}

theorem tensorPow_mul (A B : Matrix d d ℂ) :
    tensorPow A T * tensorPow B T = tensorPow (A * B) T := by
  ext x z
  simp only [tensorPow, mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : d) => A (x i) b * B b (z i))]

theorem tensorPow_conjTranspose (A : Matrix d d ℂ) : (tensorPow A T)ᴴ = tensorPow Aᴴ T := by
  ext x y
  simp [tensorPow, conjTranspose_apply, star_prod]

theorem tensorPow_posSemidef (A : Matrix d d ℂ) (hA : A.PosSemidef) : (tensorPow A T).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hB' : A = Bᴴ * B := hB
  rw [hB', ← tensorPow_mul, ← tensorPow_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

theorem trace_tensorPow (A : Matrix d d ℂ) : (tensorPow A T).trace = A.trace ^ T := by
  simp only [Matrix.trace, diag_apply, tensorPow]
  rw [← Fintype.prod_sum (fun (i : Fin T) (a : d) => A a a)]
  simp

end Tensor

section Lemma41
variable {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]

theorem recoveryEffect_eq (p : X → ℝ) (ρ : X → Matrix d d ℂ) (t : ℕ) (y : X) :
    recoveryEffect p ρ t y = (p y : ℂ) • Rint (ensembleState p ρ t) (tensorPow (ρ y) t) +
      (p y : ℂ) • (1 - WildeQIT.Recover.supportProj (ensembleState p ρ t)) := rfl

theorem per_t (p : X → ℝ) (ρ : X → Matrix d d ℂ) (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (t : ℕ) :
    QAlgorithms.IsPOVM (recoveryEffect p ρ t) ∧
    (∀ x, LinearMap.ker (ensembleState p ρ t).mulVecLin ≤
      LinearMap.ker (tensorPow (ρ x) t).mulVecLin) ∧
    (∀ x, ∑ y, outputKernelT p ρ t y x = 1) ∧
    (∀ y, ∑ x, p x * outputKernelT p ρ t y x = p y) ∧
    (∀ x y, p x * outputKernelT p ρ t y x = p y * outputKernelT p ρ t x y) := by
  set B := ensembleState p ρ t with hBdef
  set R : X → Matrix (Fin t → d) (Fin t → d) ℂ := fun x => tensorPow (ρ x) t with hRdef
  have hR : ∀ x, (R x).PosSemidef := fun x => tensorPow_posSemidef _ (hρ x).1
  have hRtr : ∀ x, (R x).trace = 1 := fun x => by
    simp only [hRdef]; rw [trace_tensorPow, (hρ x).2, one_pow]
  have hp0 : ∀ x, (0 : ℂ) ≤ (p x : ℂ) := fun x => Complex.zero_le_real.mpr (hp x).le
  have hBsum : B = ∑ x, (p x : ℂ) • R x := rfl
  have hB : B.PosSemidef := by
    rw [hBsum]; exact psd_sum _ _ (fun x _ => (hR x).smul (hp0 x))
  have hH := hB.isHermitian
  have hle : ∀ x, (B - ((p x : ℝ) : ℂ) • R x).PosSemidef := by
    intro x
    have e : B - ((p x : ℝ) : ℂ) • R x = ∑ y ∈ Finset.univ.erase x, (p y : ℂ) • R y := by
      rw [hBsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), add_sub_cancel_left]
    rw [e]; exact psd_sum _ _ (fun y _ => (hR y).smul (hp0 y))
  have hsupp : ∀ x, ((1 - WildeQIT.Recover.supportProj B) * R x).trace = 0 := fun x =>
    trace_one_sub_supportProj B (R x) hB (hR x) (p x) (hp x) (hle x)
  have hD : ∀ y, recoveryEffect p ρ t y = (p y : ℂ) • Rint B (R y) +
      (p y : ℂ) • (1 - WildeQIT.Recover.supportProj B) := fun y => recoveryEffect_eq p ρ t y
  have hsumD : ∑ y, recoveryEffect p ρ t y = 1 := by
    simp_rw [hD]
    rw [Finset.sum_add_distrib, ← Rint_sum B hH, ← hBsum, Rint_self B hB, ← Finset.sum_smul]
    rw [show (∑ y, (p y : ℂ)) = 1 by rw [← Complex.ofReal_sum, hsum]; simp, one_smul]
    abel
  -- the trace of `D_y R_x`
  have hK : ∀ y x, (recoveryEffect p ρ t y * R x).trace = (p y : ℂ) * (Rint B (R y) * R x).trace := by
    intro y x
    rw [hD, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, hsupp x, smul_zero, add_zero, smul_eq_mul]
  refine ⟨⟨fun y => ?_, hsumD⟩, fun x => ?_, fun x => ?_, fun y => ?_, fun x y => ?_⟩
  · rw [hD]
    exact ((Rint_posSemidef B _ hH (hR y)).smul (hp0 y)).add
      ((one_sub_supportProj_psd B hH).smul (hp0 y))
  · intro v hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have h0 : star v ⬝ᵥ (B *ᵥ v) = 0 := by rw [hv]; simp
    have h1 := (posSemidef_iff_dotProduct_mulVec.mp (hle x)).2 v
    rw [Matrix.sub_mulVec, dotProduct_sub, h0, zero_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul] at h1
    have h2 := (posSemidef_iff_dotProduct_mulVec.mp (hR x)).2 v
    have h1' := Complex.nonneg_iff.mp h1
    have h2' := Complex.nonneg_iff.mp h2
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at h1'
    have hzero : star v ⬝ᵥ (R x *ᵥ v) = 0 := by
      apply Complex.ext
      · simp only [Complex.zero_re]
        have : p x * (star v ⬝ᵥ (R x *ᵥ v)).re ≤ 0 := by linarith [h1'.1]
        have : (star v ⬝ᵥ (R x *ᵥ v)).re ≤ 0 := by
          by_contra hcon; push_neg at hcon; nlinarith [hp x]
        linarith [h2'.1]
      · simp only [Complex.zero_im]; exact h2'.2.symm
    exact ((hR x).dotProduct_mulVec_zero_iff v).mp hzero
  · unfold outputKernelT
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsumD, Matrix.one_mul]
    show (R x).trace.re = 1
    rw [hRtr x]; simp
  · unfold outputKernelT
    have : ∑ x, p x * (recoveryEffect p ρ t y * tensorPow (ρ x) t).trace.re =
        ((recoveryEffect p ρ t y * B).trace).re := by
      rw [hBsum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [this, hD, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, one_sub_supportProj_mul B hB, Matrix.trace_zero, smul_zero,
      add_zero, smul_eq_mul, trace_Rint_mul B _ _ hH]
    have hin : ∀ u : ℝ, (WildeQIT.Recover.supportPow B (zL u) * R y *
        WildeQIT.Recover.supportPow B (zR u) * B).trace = 1 := by
      intro u
      have e : (WildeQIT.Recover.supportPow B (zL u) * R y * WildeQIT.Recover.supportPow B (zR u) * B).trace =
          (R y * (WildeQIT.Recover.supportPow B (zR u) * B * WildeQIT.Recover.supportPow B (zL u))).trace := by
        rw [show WildeQIT.Recover.supportPow B (zL u) * R y * WildeQIT.Recover.supportPow B (zR u) * B =
          WildeQIT.Recover.supportPow B (zL u) * (R y * WildeQIT.Recover.supportPow B (zR u) * B) by
            simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [e, sandwich' B hB u, Matrix.trace_mul_comm]
      have h := hsupp y
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, sub_eq_zero] at h
      rw [← h, hRtr y]
    simp_rw [hin, mul_one]
    rw [integral_complex_ofReal, integral_betaZero]
    simp
  · unfold outputKernelT
    have e1 : (recoveryEffect p ρ t y * tensorPow (ρ x) t).trace =
        (p y : ℂ) * (Rint B (R y) * R x).trace := hK y x
    have e2 : (recoveryEffect p ρ t x * tensorPow (ρ y) t).trace =
        (p x : ℂ) * (Rint B (R x) * R y).trace := hK x y
    rw [e1, e2, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [trace_Rint_mul B _ _ hH, trace_Rint_mul B _ _ hH]
    set f : ℝ → ℂ := fun u => (betaZero u : ℂ) * (WildeQIT.Recover.supportPow B (zL u) * R y *
        WildeQIT.Recover.supportPow B (zR u) * R x).trace with hf
    have hpt : ∀ u : ℝ, (betaZero u : ℂ) * (WildeQIT.Recover.supportPow B (zL u) * R x *
        WildeQIT.Recover.supportPow B (zR u) * R y).trace = f (-u) := by
      intro u
      have hzr : zR (-u) = zL u := by unfold zR zL; push_cast; ring
      have htr : (WildeQIT.Recover.supportPow B (zL u) * R x * WildeQIT.Recover.supportPow B (zR u) *
          R y).trace = (WildeQIT.Recover.supportPow B (zR u) * R y * WildeQIT.Recover.supportPow B (zL u) *
          R x).trace := by
        rw [show WildeQIT.Recover.supportPow B (zL u) * R x * WildeQIT.Recover.supportPow B (zR u) * R y =
          (WildeQIT.Recover.supportPow B (zL u) * R x) * (WildeQIT.Recover.supportPow B (zR u) * R y) by
            simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      show _ = (betaZero (-u) : ℂ) * (WildeQIT.Recover.supportPow B (zL (-u)) * R y *
        WildeQIT.Recover.supportPow B (zR (-u)) * R x).trace
      rw [betaZero_neg, zL_neg, hzr, htr]
    have hsym : (∫ u : ℝ, (betaZero u : ℂ) * (WildeQIT.Recover.supportPow B (zL u) * R x *
        WildeQIT.Recover.supportPow B (zR u) * R y).trace) = ∫ u : ℝ, f u := by
      rw [show (fun u : ℝ => (betaZero u : ℂ) * (WildeQIT.Recover.supportPow B (zL u) * R x *
        WildeQIT.Recover.supportPow B (zR u) * R y).trace) = fun u => f (-u) from funext hpt]
      exact integral_neg_eq_self f volume
    rw [hsym]
    ring

end Lemma41


section BC
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Entrywise bounded continuous matrix-valued functions of `u`. -/
def BCM (M : ℝ → Matrix ι ι ℂ) : Prop :=
  ∀ i j, Continuous (fun u => M u i j) ∧ ∃ c : ℝ, ∀ u, ‖M u i j‖ ≤ c

theorem BCM_const (X : Matrix ι ι ℂ) : BCM (fun _ => X) :=
  fun i j => ⟨continuous_const, ‖X i j‖, fun _ => le_rfl⟩

theorem BCM_mul (M N : ℝ → Matrix ι ι ℂ) (hM : BCM M) (hN : BCM N) :
    BCM (fun u => M u * N u) := by
  intro i j
  choose hc c hcb using hM
  choose hc' c' hcb' using hN
  refine ⟨?_, ∑ k, c i k * c' k j, fun u => ?_⟩
  · simp only [mul_apply]
    exact continuous_finset_sum _ (fun k _ => (hc i k).mul (hc' k j))
  · simp only [mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
    rw [norm_mul]
    exact mul_le_mul (hcb i k u) (hcb' k j u) (norm_nonneg _) ((norm_nonneg _).trans (hcb i k u))

theorem BCM_supportPow (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (a b : ℝ) :
    BCM (fun u : ℝ => WildeQIT.Recover.supportPow A ((a : ℂ) + (b : ℂ) * ((u : ℂ) * Complex.I))) := by
  intro i j
  simp_rw [supportPow_spec A hA, conj_apply']
  have hg : ∀ k, Continuous (fun u : ℝ => gz ((a : ℂ) + (b : ℂ) * ((u : ℂ) * Complex.I)) (hA.eigenvalues k)) := by
    intro k
    unfold gz
    split_ifs
    · exact continuous_const
    · fun_prop
  refine ⟨?_, ∑ k, ∑ l, ‖(hA.eigenvectorUnitary : Matrix ι ι ℂ) i k‖ *
      (Real.exp (a * Real.log (hA.eigenvalues k)) * (if k = l then 1 else 0)) *
      ‖star ((hA.eigenvectorUnitary : Matrix ι ι ℂ) j l)‖, fun u => ?_⟩
  · refine continuous_finset_sum _ (fun k _ => continuous_finset_sum _ (fun l _ => ?_))
    simp only [diagonal_apply]
    split_ifs
    · exact (continuous_const.mul (hg k)).mul continuous_const
    · simp only [mul_zero, zero_mul]; exact continuous_const
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
    simp only [diagonal_apply]
    split_ifs
    · have := norm_gz ((a : ℂ) + (b : ℂ) * ((u : ℂ) * Complex.I)) (hA.eigenvalues k)
      have hre : ((a : ℂ) + (b : ℂ) * ((u : ℂ) * Complex.I)).re = a := by simp
      rw [hre] at this
      simpa using this
    · simp

theorem integrable_BCM (M : ℝ → Matrix ι ι ℂ) (hM : BCM M) (i j : ι) :
    Integrable (fun u : ℝ => (betaZero u : ℂ) * M u i j) := by
  obtain ⟨hc, c, hcb⟩ := hM i j
  have hβ : Integrable (fun u : ℝ => (betaZero u : ℂ)) := betaZero_integrable.ofReal
  have := hβ.bdd_mul (c := c) hc.aestronglyMeasurable (ae_of_all _ hcb)
  refine this.congr (ae_of_all _ (fun u => ?_))
  simp only
  ring

end BC

section PowerAlg
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem supportPow_mul_supportPow_half (C : Matrix ι ι ℂ) (hC : C.PosSemidef) (u : ℝ) :
    WildeQIT.Recover.supportPow C ((1 + (u : ℂ) * Complex.I) / 2) *
      WildeQIT.Recover.supportPow C ((1 - (u : ℂ) * Complex.I) / 2) = C := by
  have hH := hC.isHermitian
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  rw [supportPow_spec C hH, supportPow_spec C hH]
  conv_rhs => rw [self_spec C hH]
  rw [show U * diagonal (fun i => gz ((1 + (u : ℂ) * Complex.I) / 2) (hH.eigenvalues i)) * Uᴴ *
      (U * diagonal (fun i => gz ((1 - (u : ℂ) * Complex.I) / 2) (hH.eigenvalues i)) * Uᴴ) =
      U * (diagonal (fun i => gz ((1 + (u : ℂ) * Complex.I) / 2) (hH.eigenvalues i)) * (Uᴴ * U) *
        diagonal (fun i => gz ((1 - (u : ℂ) * Complex.I) / 2) (hH.eigenvalues i))) * Uᴴ by
      simp only [Matrix.mul_assoc]]
  rw [U_star_mul C hH, Matrix.mul_one, diagonal_mul_diagonal]
  have hf : (fun i => gz ((1 + (u : ℂ) * Complex.I) / 2) (hH.eigenvalues i) *
      gz ((1 - (u : ℂ) * Complex.I) / 2) (hH.eigenvalues i)) = fun i => ((hH.eigenvalues i : ℝ) : ℂ) := by
    funext i
    unfold gz
    split_ifs with h
    · simp [h]
    · have hx : 0 < hH.eigenvalues i := lt_of_le_of_ne (hC.eigenvalues_nonneg i) (Ne.symm h)
      rw [← Complex.exp_add]
      rw [show (1 + (u : ℂ) * Complex.I) / 2 * (Real.log (hH.eigenvalues i) : ℂ) +
          (1 - (u : ℂ) * Complex.I) / 2 * (Real.log (hH.eigenvalues i) : ℂ) =
          (Real.log (hH.eigenvalues i) : ℂ) by ring]
      rw [← Complex.ofReal_exp, Real.exp_log hx]
  rw [hf]

theorem supportProj_mul_supportPow (B : Matrix ι ι ℂ) (hB : B.IsHermitian) (z : ℂ) :
    WildeQIT.Recover.supportProj B * WildeQIT.Recover.supportPow B z =
      WildeQIT.Recover.supportPow B z := by
  set U : Matrix ι ι ℂ := (hB.eigenvectorUnitary : Matrix ι ι ℂ)
  rw [supportProj_spec B hB, supportPow_spec B hB]
  rw [show U * diagonal (fun i => if hB.eigenvalues i = 0 then (0 : ℂ) else 1) * Uᴴ *
      (U * diagonal (fun i => gz z (hB.eigenvalues i)) * Uᴴ) =
      U * (diagonal (fun i => if hB.eigenvalues i = 0 then (0 : ℂ) else 1) * (Uᴴ * U) *
        diagonal (fun i => gz z (hB.eigenvalues i))) * Uᴴ by simp only [Matrix.mul_assoc]]
  rw [U_star_mul B hB, Matrix.mul_one, diagonal_mul_diagonal]
  have hf : (fun i => (if hB.eigenvalues i = 0 then (0 : ℂ) else 1) * gz z (hB.eigenvalues i)) =
      fun i => gz z (hB.eigenvalues i) := by
    funext i; unfold gz; split_ifs with h <;> simp
  rw [hf]

theorem supportPow_mul_supportProj (B : Matrix ι ι ℂ) (hB : B.IsHermitian) (z : ℂ) :
    WildeQIT.Recover.supportPow B z * WildeQIT.Recover.supportProj B =
      WildeQIT.Recover.supportPow B z := by
  set U : Matrix ι ι ℂ := (hB.eigenvectorUnitary : Matrix ι ι ℂ)
  rw [supportProj_spec B hB, supportPow_spec B hB]
  rw [show U * diagonal (fun i => gz z (hB.eigenvalues i)) * Uᴴ *
      (U * diagonal (fun i => if hB.eigenvalues i = 0 then (0 : ℂ) else 1) * Uᴴ) =
      U * (diagonal (fun i => gz z (hB.eigenvalues i)) * (Uᴴ * U) *
        diagonal (fun i => if hB.eigenvalues i = 0 then (0 : ℂ) else 1)) * Uᴴ by
      simp only [Matrix.mul_assoc]]
  rw [U_star_mul B hB, Matrix.mul_one, diagonal_mul_diagonal]
  have hf : (fun i => gz z (hB.eigenvalues i) * (if hB.eigenvalues i = 0 then (0 : ℂ) else 1)) =
      fun i => gz z (hB.eigenvalues i) := by
    funext i; unfold gz; split_ifs with h <;> simp
  rw [hf]

end PowerAlg

section Rot
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem BCM_pow_fun (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (f : ℝ → ℂ) (a b : ℝ)
    (hf : ∀ u, f u = (a : ℂ) + (b : ℂ) * ((u : ℂ) * Complex.I)) :
    BCM (fun u : ℝ => WildeQIT.Recover.supportPow A (f u)) := by
  have : (fun u : ℝ => WildeQIT.Recover.supportPow A (f u)) =
      fun u : ℝ => WildeQIT.Recover.supportPow A ((a : ℂ) + (b : ℂ) * ((u : ℂ) * Complex.I)) :=
    funext (fun u => by rw [hf u])
  rw [this]
  exact BCM_supportPow A hA a b

theorem BCM_rot (A B' X : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B'.IsHermitian) :
    BCM (fun u : ℝ => WildeQIT.Recover.supportPow A ((1 - (u : ℂ) * Complex.I) / 2) *
      WildeQIT.Recover.supportPow B' (-((1 - (u : ℂ) * Complex.I) / 2)) * X *
      WildeQIT.Recover.supportPow B' (-((1 + (u : ℂ) * Complex.I) / 2)) *
      WildeQIT.Recover.supportPow A ((1 + (u : ℂ) * Complex.I) / 2)) := by
  refine BCM_mul _ _ (BCM_mul _ _ (BCM_mul _ _ (BCM_mul _ _ ?_ ?_) (BCM_const _)) ?_) ?_
  · exact BCM_pow_fun A hA _ (1 / 2) (-1 / 2) (fun u => by push_cast; ring)
  · exact BCM_pow_fun B' hB _ (-1 / 2) (1 / 2) (fun u => by push_cast; ring)
  · exact BCM_pow_fun B' hB _ (-1 / 2) (-1 / 2) (fun u => by push_cast; ring)
  · exact BCM_pow_fun A hA _ (1 / 2) (1 / 2) (fun u => by push_cast; ring)

theorem trace_rot (A B Y : Matrix ι ι ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) (u : ℝ) :
    (WildeQIT.Recover.supportPow A ((1 - (u : ℂ) * Complex.I) / 2) *
      WildeQIT.Recover.supportPow B (-((1 - (u : ℂ) * Complex.I) / 2)) *
      (WildeQIT.Recover.supportProj B * Y * WildeQIT.Recover.supportProj B) *
      WildeQIT.Recover.supportPow B (-((1 + (u : ℂ) * Complex.I) / 2)) *
      WildeQIT.Recover.supportPow A ((1 + (u : ℂ) * Complex.I) / 2)).trace =
    (WildeQIT.Recover.supportPow B (zL u) * A * WildeQIT.Recover.supportPow B (zR u) * Y).trace := by
  set Ca1 := WildeQIT.Recover.supportPow A ((1 - (u : ℂ) * Complex.I) / 2)
  set Ca2 := WildeQIT.Recover.supportPow A ((1 + (u : ℂ) * Complex.I) / 2)
  set P := WildeQIT.Recover.supportProj B
  have hz1 : -((1 - (u : ℂ) * Complex.I) / 2) = zR u := by unfold zR; ring
  have hz2 : -((1 + (u : ℂ) * Complex.I) / 2) = zL u := by unfold zL; ring
  rw [hz1, hz2]
  set Bm1 := WildeQIT.Recover.supportPow B (zR u) with hBm1
  set Bm2 := WildeQIT.Recover.supportPow B (zL u) with hBm2
  rw [show Ca1 * Bm1 * (P * Y * P) * Bm2 * Ca2 = (Ca1 * Bm1 * (P * Y * P) * Bm2) * Ca2 from rfl,
    Matrix.trace_mul_comm]
  rw [show Ca2 * (Ca1 * Bm1 * (P * Y * P) * Bm2) = (Ca2 * Ca1) * (Bm1 * (P * Y * P) * Bm2) by
    simp only [Matrix.mul_assoc]]
  rw [supportPow_mul_supportPow_half A hA u]
  rw [show A * (Bm1 * (P * Y * P) * Bm2) = (A * (Bm1 * P) * Y) * (P * Bm2) by
    simp only [Matrix.mul_assoc]]
  rw [hBm1, hBm2, supportPow_mul_supportProj B hB, supportProj_mul_supportPow B hB,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Rot

end L41

open L41 in
theorem solution {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
    (p : X → ℝ) (ρ : X → Matrix d d ℂ) (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (k : ℕ) (W : X → Fin k → ℝ)
    (hW0 : ∀ x a, 0 ≤ W x a) (hW1 : ∀ x, ∑ a, W x a = 1) (t : ℕ) :
    let C : Fin k → Matrix (Fin t → d) (Fin t → d) ℂ :=
      fun a => ∑ x, ((p x * W x a : ℝ) : ℂ) • tensorPow (ρ x) t
    let B : Matrix (Fin t → d) (Fin t → d) ℂ := ensembleState p ρ t
    ∑ a, C a = B ∧
    (∀ a : Fin k,
      Matrix.of (fun i j => ∫ u : ℝ, (betaZero u : ℂ) *
          (WildeQIT.Recover.supportPow B (-(1 + (u : ℂ) * Complex.I) / 2) * C a *
            WildeQIT.Recover.supportPow B (-(1 - (u : ℂ) * Complex.I) / 2)) i j) +
        ((∑ x, p x * W x a : ℝ) : ℂ) • (1 - WildeQIT.Recover.supportProj B) =
      ∑ x, (W x a : ℂ) • recoveryEffect p ρ t x) ∧
    ∀ (a : Fin k) (Y : Matrix (Fin t → d) (Fin t → d) ℂ),
      ∑ q, labelCompletion C Y (a, q) (a, q) =
        ((∑ x, (W x a : ℂ) • recoveryEffect p ρ t x) * Y).trace := by
  intro C B
  set R : X → Matrix (Fin t → d) (Fin t → d) ℂ := fun x => tensorPow (ρ x) t with hRdef
  have hR : ∀ x, (R x).PosSemidef := fun x => tensorPow_posSemidef _ (hρ x).1
  have hRtr : ∀ x, (R x).trace = 1 := fun x => by
    simp only [hRdef]; rw [trace_tensorPow, (hρ x).2, one_pow]
  have hBsum : B = ∑ x, (p x : ℂ) • R x := rfl
  have hB : B.PosSemidef := by
    rw [hBsum]; exact psd_sum _ _ (fun x _ => (hR x).smul (Complex.zero_le_real.mpr (hp x).le))
  have hH := hB.isHermitian
  have hC : ∀ a, (C a).PosSemidef := fun a => psd_sum _ _ (fun x _ =>
    (hR x).smul (Complex.zero_le_real.mpr (mul_nonneg (hp x).le (hW0 x a))))
  have hCB : ∑ a, C a = B := by
    simp only [C]
    rw [Finset.sum_comm, hBsum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_smul]
    congr 1
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, hW1 x, mul_one]
  have h2 : ∀ a : Fin k, Rint B (C a) + ((∑ x, p x * W x a : ℝ) : ℂ) • (1 - WildeQIT.Recover.supportProj B) =
      ∑ x, (W x a : ℂ) • recoveryEffect p ρ t x := by
    intro a
    simp_rw [recoveryEffect_eq]
    simp only [C]
    rw [Rint_sum B hH]
    simp_rw [smul_add, smul_smul]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul]
    congr 1
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      congr 1; push_cast; ring
    · congr 1
      push_cast
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
  refine ⟨hCB, fun a => h2 a, fun a Y => ?_⟩
  rw [← h2 a, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    trace_Rint_mul B _ _ hH]
  have hbd : ∀ (F : Fin k → Matrix (Fin t → d) (Fin t → d) ℂ) (q : Fin t → d),
      DimFreeShadow.blockDiag F (a, q) (a, q) = F a q q := by
    intro F q; simp [DimFreeShadow.blockDiag]
  simp only [labelCompletion, labelRecovery, labelRotated, Matrix.add_apply,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hbd]
  rw [hCB]
  rw [Finset.sum_add_distrib]
  set P := WildeQIT.Recover.supportProj B with hP
  -- the spectator part
  have htrC : ∑ q, (C a) q q = ((∑ x, p x * W x a : ℝ) : ℂ) := by
    have : ∑ q, (C a) q q = (C a).trace := rfl
    rw [this]
    simp only [C]
    rw [Matrix.trace_sum]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Matrix.trace_smul, smul_eq_mul]
    have := hRtr x
    simp only [hRdef] at this
    rw [this, mul_one]
  have hsec : ∑ q, ((1 - P) * Y).trace * (C a) q q =
      ((∑ x, p x * W x a : ℝ) : ℂ) * ((1 - P) * Y).trace := by
    rw [← Finset.mul_sum, htrC, mul_comm]
  rw [hsec]
  refine congrArg (· + ((∑ x, p x * W x a : ℝ) : ℂ) * ((1 - P) * Y).trace) ?_
  -- the integral part
  have hBC := BCM_rot (C a) B (P * Y * P) (hC a).isHermitian hH
  rw [← integral_finset_sum _ (fun q _ => integrable_BCM _ hBC q q)]
  refine integral_congr_ae (ae_of_all _ (fun u => ?_))
  simp only
  rw [← Finset.mul_sum]
  exact congrArg _ (trace_rot (C a) B Y (hC a) hH u)
