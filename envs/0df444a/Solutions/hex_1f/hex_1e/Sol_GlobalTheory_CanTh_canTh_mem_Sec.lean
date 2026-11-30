-- Prove2me | solution 1 for GlobalTheory.CanTh.canTh_mem_Sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:55:35.231144+00:00
-- url     : https://prove2.me/submissions/c7af0783-4258-4952-acbb-55b4111bbfa0

import Mathlib
import Definitions.hex_bc.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CubeIcoMeas
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L2CanThEqInvSqrtTwoPowMulDetIm
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_CanTh_mem_lat_torus
import Theorems.hex_37.hex_43.Thm_GlobalTheory_CanTh_torus_ka
import Theorems.hex_f1.hex_5a.Thm_GlobalTheory_CanTh_canTh_add_period
import Theorems.hex_a5.hex_ed.Thm_GlobalTheory_CanTh_differentiable_canTh
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open Complex Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Real
open GlobalTheory GlobalTheory.CanTh
noncomputable section
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
variable (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef)
  (φ : EuclideanSpace ℂ (Fin g) ≃ₗ[ℂ] (Fin g → ℂ))
variable (hφ : ∀ v w, Hf v w = hermForm (imInv τ) (φ v) (φ w))
variable (a b : Fin g → ℝ)
namespace GlobalTheory.CanTh
theorem _root_.solution : (fun v => canTh τ a b (φ v)) ∈ (torus hs hp φ hφ a b).Sec 1 := by
  show _ ∧ _
  refine ⟨(differentiable_canTh hp a b).comp
    (LinearMap.toContinuousLinearMap φ.toLinearMap).differentiable, ?_⟩
  intro γ hγ v
  obtain ⟨m, n, h⟩ := (mem_lat_torus hs hp φ hφ a b γ).1 hγ
  beta_reduce
  rw [map_add, h, canTh_add_period hs hp a b m n rfl, torus_ka hs hp φ hφ a b h, hφ, hφ, h]
  simp only [Nat.cast_one, one_mul]
  ring_nf
end GlobalTheory.CanTh
