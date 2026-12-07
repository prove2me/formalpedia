-- Prove2me | solution 1 for GlobalTheory.T.continuous_of_smooth_real_GL3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:04.609781+00:00
-- url     : https://prove2.me/submissions/2760d6d3-72b1-4046-b6ed-01706e99ba24

import Mathlib
import Definitions.hex_e4.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfSmoothRealGL3
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_26.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfSmoothRealGL3Statement
import Theorems.hex_5e.hex_57.Thm_GlobalTheory_CompanionTheory_GL2Factorization_smoothR_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ W : GL (Fin 3) ℝ → ℂ, SmoothR W → Continuous W := by
  first | exact @GlobalTheory.CompanionTheory.GL2Factorization.smoothR_continuous | exact GlobalTheory.CompanionTheory.GL2Factorization.smoothR_continuous | (intros; apply GlobalTheory.CompanionTheory.GL2Factorization.smoothR_continuous <;> assumption)
end _root_.GlobalTheory.T
