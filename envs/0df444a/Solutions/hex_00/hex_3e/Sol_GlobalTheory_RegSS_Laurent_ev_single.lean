-- Prove2me | solution 1 for GlobalTheory.RegSS.Laurent.ev_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:03:36.216662+00:00
-- url     : https://prove2.me/submissions/c84f4809-1082-4dc1-a8f6-ec4d9b11167a

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_23.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusLaurentPolynomialPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.Laurent
variable {F : Type} [Field F] {s : ℕ}
namespace GlobalTheory.RegSS.Laurent
theorem _root_.solution (t : Fin s → Fˣ) (a : Fin s → ℤ) (c : F) :
    ev t (AddMonoidAlgebra.single a c) = c * ((∏ j, t j ^ a j : Fˣ) : F) := by
  rw [ev, AddMonoidAlgebra.lift_single]; rfl
end GlobalTheory.RegSS.Laurent
