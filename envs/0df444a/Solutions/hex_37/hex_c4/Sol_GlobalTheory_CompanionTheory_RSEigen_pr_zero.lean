-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSEigen.pr_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:30.726241+00:00
-- url     : https://prove2.me/submissions/dd93dba5-229b-47ab-bca8-42ca0a68458f

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_f0.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftFourierCoefficients
import Theorems.hex_e6.hex_c2.Thm_GlobalTheory_CompanionTheory_RSEigen_pr_right
import Theorems.hex_a3.hex_d9.Thm_GlobalTheory_CompanionTheory_RSEigen_pr_left
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEigen
open Ad3 Ad3.R
variable {μ : Measure G2} {𝓕 : Set G2} {mK : Measure KA} {𝓓 : Set Jd} {φ : G2 → ℂ}
namespace GlobalTheory.CompanionTheory.RSEigen
theorem _root_.solution (hS : Set0 μ 𝓕 mK 𝓓) (hG : G1) {ω : HeckeCharacter ℚ} (hc : Continuous φ)
    (hb : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C) (hl : LInv φ)
    (hz : ∀ (z : Jd) g, φ (dg2 z z * g) = (ω.toIdele z : ℂ) * φ g) {Y X X' : G2} {w w' : ℂ} (hw : ‖w‖ = 1)
    (hX : ∀ g, φ (g * X) = w * φ g) (hX' : ∀ g, φ (g * X') = w' * φ g) (hcomm : X * Y = Y * X')
    (hne : w ≠ w') : pr μ 𝓕 φ Y 1 = 0 := by
  have h1 := pr_left (Y := Y) hS hG hc hb hl hz hw hX
  rw [hcomm, pr_right hX'] at h1
  have : (w' - w) * pr μ 𝓕 φ Y 1 = 0 := by rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact h
end GlobalTheory.CompanionTheory.RSEigen
