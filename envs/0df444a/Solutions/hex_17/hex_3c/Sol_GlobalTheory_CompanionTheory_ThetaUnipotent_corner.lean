-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaUnipotent.corner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:52:35.268128+00:00
-- url     : https://prove2.me/submissions/d50708f6-ec1b-41b5-8afb-c2a0e8a5a367

import Mathlib
import Definitions.hex_7b.hex_f0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_GENSL
import Definitions.hex_e4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalWhittakerUnipotentCharacter
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Definitions.hex_70.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicator
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_6e.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaUnipotentInvariance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3.R (G2 Jd md KA LInv pri dia2 pt)
open scoped NumberField.AdeleRing ValuativeRel ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaUnipotent
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace GlobalTheory.CompanionTheory.ThetaUnipotent
theorem _root_.solution (g : GL (Fin 2) F) :
    g.val 1 0 / (g.val).det = 0 → g.val 0 0 / (g.val).det * g.val 1 1 = 1 := by
  have hΔ : (g.val).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det g.val).1 g.isUnit).ne_zero
  intro h0
  have hC : g.val 1 0 = 0 := by
    rcases div_eq_zero_iff.1 h0 with h1 | h1
    · exact h1
    · exact absurd h1 hΔ
  have hD : (g.val).det = g.val 0 0 * g.val 1 1 := by
    rw [Matrix.det_fin_two g.val, hC]
    ring
  rw [div_mul_eq_mul_div, ← hD]
  exact div_self hΔ
end GlobalTheory.CompanionTheory.ThetaUnipotent
