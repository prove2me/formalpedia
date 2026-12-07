-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSEigen.trans_bdd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T09:59:56.573183+00:00
-- url     : https://prove2.me/submissions/6e06b3ef-aba9-4635-808c-3c1120c4380c

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_f0.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftFourierCoefficients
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
theorem solution (hb : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C) (A B : G2) :
    ∃ C : ℝ, ∀ g, ‖φ (g * A) * conj (φ (g * B))‖ ≤ C := by
  rcases hb with ⟨C, hC⟩
  have hC0 : 0 ≤ C := (norm_nonneg (φ 1)).trans (hC 1)
  refine ⟨C * C, fun g => ?_⟩
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (hC _) (hC _) (norm_nonneg _) hC0
