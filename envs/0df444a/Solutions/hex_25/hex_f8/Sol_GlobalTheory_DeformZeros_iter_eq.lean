-- Prove2me | solution 1 for GlobalTheory.DeformZeros.iter_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:02:29.289484+00:00
-- url     : https://prove2.me/submissions/0972af03-5c8c-41c3-98f9-04f87e56425f

import Mathlib
import Definitions.hex_e2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NewtonPowerSeriesSurjectiveLinearizationSolutionStatement
import Definitions.hex_dc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesTaylorSubstFirstOrderStatement
import Definitions.hex_dd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeformMultipleZerosLinearFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option linter.deprecated false
open GlobalTheory GlobalTheory.DeformZeros
variable {k J I : Type} [Field k] [Fintype J] [Fintype I]
namespace GlobalTheory.DeformZeros
theorem _root_.solution (f : PowerSeries k) (l : ℕ) :
    (PowerSeries.derivativeFun)^[l] f = (PowerSeries.derivative k)^[l] f := by
  induction l generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl
end GlobalTheory.DeformZeros
