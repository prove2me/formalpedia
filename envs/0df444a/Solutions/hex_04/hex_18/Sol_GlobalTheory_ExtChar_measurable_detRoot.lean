-- Prove2me | solution 1 for GlobalTheory.ExtChar.measurable_detRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:31:51.228229+00:00
-- url     : https://prove2.me/submissions/853d4806-afb6-4e06-b946-85f02ac104ca

import Mathlib
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_10.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AestronglyMeasurableExtChar
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_fe.Thm_GlobalTheory_DSSU_borelSpace_SUJ
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar)
noncomputable section
open GlobalTheory GlobalTheory.ExtChar
attribute [local instance] GlobalTheory.SqIntSU.circleBorelMS GlobalTheory.SqIntSU.circleBorelSpace GlobalTheory.SqIntSU.circleHaar_isHaar
  GlobalTheory.SqIntSU.circleHaar_finite GlobalTheory.SqIntSU.locallyCompact_special GlobalTheory.SqIntSU.secondCountable_special
  GlobalTheory.SqIntSU.sigmaCompact_special GlobalTheory.DSSU.borelSpace_SUJ
variable {n : ℕ} (ε : Fin n → Bool)
namespace GlobalTheory.ExtChar
theorem _root_.solution : Measurable (detRoot (n := n) ε) := by
  have hdet : Continuous fun x : UJ ε => (umat x).det :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_det
  have h1 : Measurable fun x : UJ ε => Complex.arg (umat x).det / (n : ℝ) :=
    (Complex.measurable_arg.comp hdet.measurable).div_const _
  exact Circle.exp.continuous.measurable.comp h1
end GlobalTheory.ExtChar
