-- Prove2me | solution 1 for angCoeffD2_eq_ann
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:07.89245+00:00
-- url     : https://prove2.me/submissions/ffe62cbc-4435-4b65-8a02-a1157e87e6c3

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_40.hex_7b.Thm_integral_exp_mul_deriv_of_periodic
public import Theorems.hex_8f.hex_a5.Thm_hasDerivAt_polar_angle
public import Theorems.hex_66.hex_3d.Thm_polar_mem_annulus
public import Theorems.hex_60.hex_14.Thm_ann_hasFDerivAt
public import Theorems.hex_9b.hex_ff.Thm_ann_hasFDerivAt_fderiv
public import Theorems.hex_e7.hex_c5.Thm_helmholtz_polar_ann
public import Theorems.hex_5c.hex_6f.Thm_continuous_polar_comp_ann
public import Theorems.hex_8f.hex_7e.Thm_continuous_fderiv_polar_comp_ann
public import Theorems.hex_d3.hex_6d.Thm_continuous_fderiv_fderiv_polar_comp_ann

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (annulus a b)) (n : ℤ) {ρ : ℝ} (ha : 0 ≤ a)
    (hρ : ρ ∈ Ioo a b) :
    angCoeffD2 ψ n ρ = -(angCoeffD ψ n ρ) / ρ -
      ((k : ℂ) ^ 2 - (n : ℂ) ^ 2 / (ρ : ℂ) ^ 2) * angCoeff ψ n ρ := by
  have habs : |ρ| ∈ Ioo a b := by rw [abs_of_pos (ha.trans_lt hρ.1)]; exact hρ
  obtain ⟨z, hz⟩ : ∃ z : ℝ → ℂ, z = fun θ : ℝ => (ρ : ℂ) * cexp (θ * I) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun θ => ψ (z θ) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1 : ℝ → ℂ, F1 = fun θ => fderiv ℝ ψ (z θ) (z θ * I) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2 : ℝ → ℂ, F2 = fun θ =>
    fderiv ℝ (fderiv ℝ ψ) (z θ) (z θ * I) (z θ * I) + fderiv ℝ ψ (z θ) (z θ * I * I) :=
    ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G1 : ℝ → ℂ, G1 = fun θ : ℝ => fderiv ℝ ψ (z θ) (cexp (θ * I)) :=
    ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G2 : ℝ → ℂ, G2 = fun θ : ℝ =>
    fderiv ℝ (fderiv ℝ ψ) (z θ) (cexp (θ * I)) (cexp (θ * I)) := ⟨_, rfl⟩
  have cL : Continuous fun θ => fderiv ℝ ψ (z θ) := by
    rw [hz]; exact continuous_fderiv_polar_comp_ann hψ habs
  have cB : Continuous fun θ => fderiv ℝ (fderiv ℝ ψ) (z θ) := by
    rw [hz]; exact continuous_fderiv_fderiv_polar_comp_ann hψ habs
  have hzc : Continuous z := by rw [hz]; fun_prop
  have ce : Continuous fun θ : ℝ => cexp (θ * I) := by fun_prop
  have cu : Continuous fun θ : ℝ => cexp (-(n * θ * I)) := by fun_prop
  have cF : Continuous F := by rw [hF, hz]; exact continuous_polar_comp_ann hψ habs
  have cF1 : Continuous F1 := by rw [hF1]; exact cL.clm_apply (hzc.mul continuous_const)
  have cF2 : Continuous F2 := by
    rw [hF2]
    exact ((cB.clm_apply (hzc.mul continuous_const)).clm_apply (hzc.mul continuous_const)).add
      (cL.clm_apply ((hzc.mul continuous_const).mul continuous_const))
  have cG1 : Continuous G1 := by rw [hG1]; exact cL.clm_apply ce
  have cG2 : Continuous G2 := by rw [hG2]; exact (cB.clm_apply ce).clm_apply ce
  have hzm : ∀ θ, z θ ∈ annulus a b := fun θ => by rw [hz]; exact polar_mem_annulus θ habs
  have hzd : ∀ θ, HasDerivAt z (z θ * I) θ := fun θ => by
    rw [hz]; exact hasDerivAt_polar_angle ρ θ
  have dF : ∀ θ, HasDerivAt F (F1 θ) θ := fun θ => by
    rw [hF, hF1]; exact ((ann_hasFDerivAt hψ) (hzm θ)).comp_hasDerivAt θ (hzd θ)
  have dF1 : ∀ θ, HasDerivAt F1 (F2 θ) θ := fun θ => by
    rw [hF1, hF2]
    exact (((ann_hasFDerivAt_fderiv hψ) (hzm θ)).comp_hasDerivAt θ (hzd θ)).clm_apply
      ((hzd θ).mul_const I)
  have hz2 : z (2 * π) = z 0 := by
    rw [hz]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, Complex.exp_two_pi_mul_I,
      mul_one]
  have pF : F (2 * π) = F 0 := by rw [hF]; simp only [hz2]
  have pF1 : F1 (2 * π) = F1 0 := by rw [hF1]; simp only [hz2]
  have i1 := integral_exp_mul_deriv_of_periodic dF cF1 pF n
  have i2 := integral_exp_mul_deriv_of_periodic dF1 cF2 pF1 n
  have hpt : ∀ θ : ℝ, (ρ : ℂ) ^ 2 * G2 θ + F2 θ + ρ * G1 θ + (k : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * F θ
      = 0 := fun θ => by
    have := helmholtz_polar_ann hψ θ habs
    rw [hG2, hF2, hG1, hF, hz]
    exact this
  have hsplit : ∀ θ : ℝ, cexp (-(n * θ * I)) * ((ρ : ℂ) ^ 2 * G2 θ + F2 θ + ρ * G1 θ +
      (k : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * F θ) = (ρ : ℂ) ^ 2 * (cexp (-(n * θ * I)) * G2 θ) +
      cexp (-(n * θ * I)) * F2 θ + ρ * (cexp (-(n * θ * I)) * G1 θ) +
      (k : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (cexp (-(n * θ * I)) * F θ) := fun θ => by ring
  have hint : (ρ : ℂ) ^ 2 * (∫ θ in (0 : ℝ)..2 * π, cexp (-(n * θ * I)) * G2 θ) +
      (∫ θ in (0 : ℝ)..2 * π, cexp (-(n * θ * I)) * F2 θ) +
      ρ * (∫ θ in (0 : ℝ)..2 * π, cexp (-(n * θ * I)) * G1 θ) +
      (k : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * (∫ θ in (0 : ℝ)..2 * π, cexp (-(n * θ * I)) * F θ) = 0 := by
    have h0 : ∫ θ in (0 : ℝ)..2 * π, cexp (-(n * θ * I)) * ((ρ : ℂ) ^ 2 * G2 θ + F2 θ +
        ρ * G1 θ + (k : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * F θ) = 0 := by simp [hpt]
    rw [intervalIntegral.integral_congr (fun θ _ => hsplit θ)] at h0
    have c2 := continuous_const (y := (ρ : ℂ) ^ 2) |>.mul (cu.mul cG2)
    have c1 := continuous_const (y := (ρ : ℂ)) |>.mul (cu.mul cG1)
    have c0 := continuous_const (y := (k : ℂ) ^ 2 * (ρ : ℂ) ^ 2) |>.mul (cu.mul cF)
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
    · exact h0
    · exact c2.intervalIntegrable _ _
    · exact (cu.mul cF2).intervalIntegrable _ _
    · exact (c2.add (cu.mul cF2)).intervalIntegrable _ _
    · exact c1.intervalIntegrable _ _
    · exact ((c2.add (cu.mul cF2)).add c1).intervalIntegrable _ _
    · exact c0.intervalIntegrable _ _
  have hD2 : angCoeffD2 ψ n ρ = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
      cexp (-(n * θ * I)) * G2 θ := by rw [hG2, hz]; rfl
  have hD1 : angCoeffD ψ n ρ = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
      cexp (-(n * θ * I)) * G1 θ := by rw [hG1, hz]; rfl
  have hD0 : angCoeff ψ n ρ = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
      cexp (-(n * θ * I)) * F θ := by rw [hF, hz]; rfl
  rw [hD2, hD1, hD0]
  rw [i2, i1] at hint
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast (ha.trans_lt hρ.1).ne'
  generalize (∫ θ in (0 : ℝ)..2 * π, cexp (-(n * θ * I)) * G2 θ) = A2 at hint ⊢
  generalize (∫ θ in (0 : ℝ)..2 * π, cexp (-(n * θ * I)) * G1 θ) = A1 at hint ⊢
  generalize (∫ θ in (0 : ℝ)..2 * π, cexp (-(n * θ * I)) * F θ) = A0 at hint ⊢
  field_simp
  linear_combination hint - (n : ℂ) ^ 2 * A0 * I_sq
