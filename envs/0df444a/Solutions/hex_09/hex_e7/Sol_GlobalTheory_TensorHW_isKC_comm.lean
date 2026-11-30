-- Prove2me | solution 1 for GlobalTheory.TensorHW.isKC_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:28:44.296763+00:00
-- url     : https://prove2.me/submissions/86699707-b800-43ee-8248-31d8dab4350a

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Theorems.hex_86.hex_03.Thm_GlobalTheory_TensorHW_isKC_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.TensorHW
variable {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.TensorHW
theorem _root_.solution {Y Z : Mat p q} (hY : IsKC Y) (hZ : IsKC Z) : IsKC (Y * Z - Z * Y) := by
  intro a b hab
  rw [Matrix.sub_apply, isKC_mul hY hZ a b hab, isKC_mul hZ hY a b hab, sub_zero]
end GlobalTheory.TensorHW
