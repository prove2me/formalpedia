-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerGL2Bound.rad_le_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:04:36.017804+00:00
-- url     : https://prove2.me/submissions/e94795b5-e36d-4aa8-8909-23ae9c54fc93

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Definitions.hex_df.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLe
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Definitions.hex_5b.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPow
import Definitions.hex_bf.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl2ComplexIwasawaDecomposition
import Definitions.hex_38.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteBoundComplex
import Definitions.hex_d3.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL2BoundComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerGL2Bound
namespace GlobalTheory.CompanionTheory.WhittakerGL2Bound
theorem _root_.solution (s : ℝ) {r : ℝ} (hr : 0 < r) : rad s r ≤ r * (1 + r ^ 2)⁻¹ := by
  unfold rad
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  have h : (1 + (r * s) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (r * s)])
  have h0 : 0 ≤ (1 + r ^ 2)⁻¹ := by positivity
  nlinarith
end GlobalTheory.CompanionTheory.WhittakerGL2Bound
