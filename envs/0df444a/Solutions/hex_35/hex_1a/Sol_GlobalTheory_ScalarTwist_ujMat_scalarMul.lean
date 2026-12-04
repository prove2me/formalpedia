-- Prove2me | solution 1 for GlobalTheory.ScalarTwist.ujMat_scalarMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:36:01.741551+00:00
-- url     : https://prove2.me/submissions/8311a6f6-0aed-4f55-9b2c-40055dccc508

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_9d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UjMatScalarMul
import Theorems.hex_2f.hex_fe.Thm_GlobalTheory_DSSU_borelSpace_SUJ
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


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
open GlobalTheory GlobalTheory.ScalarTwist
attribute [local instance] GlobalTheory.SqIntSU.circleBorelMS GlobalTheory.SqIntSU.circleBorelSpace GlobalTheory.SqIntSU.circleHaar_isHaar
  GlobalTheory.SqIntSU.circleHaar_finite GlobalTheory.SqIntSU.locallyCompact_special GlobalTheory.SqIntSU.secondCountable_special
  GlobalTheory.SqIntSU.sigmaCompact_special GlobalTheory.DSSU.borelSpace_SUJ
namespace GlobalTheory.ScalarTwist
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (z : Circle) (g : SUJ ε) :
    ujMat ε (scalarMul ε (z, g)) = (z : ℂ) • suMat ε g := by
  show umat (GlobalTheory.SqIntSU.unitScalar ε z) * umat (g : UJ ε) = _
  rw [GlobalTheory.SqIntSU.umat_unitScalar, Matrix.smul_mul, Matrix.one_mul]
  rfl
end GlobalTheory.ScalarTwist
