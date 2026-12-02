-- Prove2me | solution 1 for DeGiorgi.deGiorgi_preiter_abstract
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:41.450354+00:00
-- url     : https://prove2.me/submissions/705458ea-b852-4067-baec-1a6aa37c203a

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
section WeightedPDE
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d] in
@[simp] private lemma MemW1pWitness.sub_const_weakGrad
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (c : ℝ) (x : E) :
    (hu.sub_const hΩ c).weakGrad x = hu.weakGrad x := rfl
omit [NeZero d] in
@[simp] private lemma MemW1pWitness.sub_weakGrad
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω)
    (x : E) :
    (hu.sub hv).weakGrad x = hu.weakGrad x - hv.weakGrad x := rfl
end WeightedPDE
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution
    {d : ℕ} (hd : 0 < (d : ℝ))
    {Ilam Iθ G m Csob Cenergy θ lam : ℝ}
    (hCsob : 0 ≤ Csob) (hCenergy : 0 ≤ Cenergy)
    (hIθ : 0 ≤ Iθ) (hm : 0 ≤ m)
    (hsob : Ilam ≤ Csob * G * m ^ (2 / (d : ℝ)))
    (hmeasure : m ≤ ((lam - θ) ^ 2)⁻¹ * Iθ)
    (henergy : G ≤ Cenergy * Iθ) :
    Ilam ≤
      Csob * Cenergy * ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) * Iθ := by
  have hexp_nonneg : 0 ≤ 2 / (d : ℝ) := by positivity
  have hm_pow :
      m ^ (2 / (d : ℝ)) ≤ ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) := by
    exact Real.rpow_le_rpow hm hmeasure hexp_nonneg
  have hGI :
      G * m ^ (2 / (d : ℝ)) ≤
        (Cenergy * Iθ) * ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) := by
    exact mul_le_mul henergy hm_pow (by positivity) (by positivity)
  calc
    Ilam ≤ Csob * (G * m ^ (2 / (d : ℝ))) := by
      simpa [mul_assoc] using hsob
    _ ≤ Csob * ((Cenergy * Iθ) * ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left hGI hCsob
    _ = Csob * Cenergy * ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) * Iθ := by
      ring
end DeGiorgi
