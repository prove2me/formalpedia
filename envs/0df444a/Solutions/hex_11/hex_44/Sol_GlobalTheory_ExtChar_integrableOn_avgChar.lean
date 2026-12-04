-- Prove2me | solution 1 for GlobalTheory.ExtChar.integrableOn_avgChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:31.793478+00:00
-- url     : https://prove2.me/submissions/0a588e5b-2471-4b10-a60f-fd3835fa7698

import Mathlib
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyIntegrableExtChar
import Theorems.hex_c5.hex_fa.Thm_GlobalTheory_ExtChar_integrableOn_translate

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
open GlobalTheory GlobalTheory.ExtChar
attribute [local instance] GlobalTheory.SqIntSU.circleBorelMS GlobalTheory.SqIntSU.circleBorelSpace GlobalTheory.SqIntSU.circleHaar_isHaar
  GlobalTheory.SqIntSU.circleHaar_finite GlobalTheory.SqIntSU.locallyCompact_special GlobalTheory.SqIntSU.secondCountable_special
  GlobalTheory.SqIntSU.sigmaCompact_special
namespace GlobalTheory.ExtChar
theorem _root_.solution {n : ℕ} [NeZero n] (ε : Fin n → Bool) (μ' : Measure (SUJ ε)) [μ'.IsHaarMeasure]
    (m : ℤ) (Θ' : SUJ ε → ℂ) (h : LocallyIntegrable Θ' μ') {K : Set (SUJ ε)} (hK : IsCompact K) :
    IntegrableOn (avgChar ε m Θ') K μ' := by
  unfold avgChar
  exact (integrable_finset_sum _ fun j _ => (integrableOn_translate ε μ' Θ' h _ hK).const_mul _).const_mul _
end GlobalTheory.ExtChar
