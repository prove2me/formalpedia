-- Prove2me | solution 1 for GlobalTheory.LeviIso.MapRadial.continuous_hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:57:57.801128+00:00
-- url     : https://prove2.me/submissions/b456da25-d14c-498d-84c4-30414299b628

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_4b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeWholeGroup
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarComplexGLMatricesConjAndSingularNull
import Definitions.hex_71.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HilbertSchmidtEqReTrace
import Definitions.hex_b0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeSublevelAsymptoticsProdStatement
import Definitions.hex_51.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeHaarComplexGLInverseStatement
import Definitions.hex_76.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EuclideanBallAsymptoticsFinitePiStatement
import Definitions.hex_d2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRadialMapUnitaryLeviBlockProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open GlobalTheory GlobalTheory.LeviIso GlobalTheory.LeviIso.MapRadial
namespace GlobalTheory.LeviIso.MapRadial
theorem _root_.solution {n : ℕ} : Continuous (Formalism.REAL.hs : Matrix (Fin n) (Fin n) ℂ → ℝ) := by
  unfold Formalism.REAL.hs
  fun_prop
end GlobalTheory.LeviIso.MapRadial
