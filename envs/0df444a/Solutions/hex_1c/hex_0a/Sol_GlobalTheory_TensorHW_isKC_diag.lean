-- Prove2me | solution 1 for GlobalTheory.TensorHW.isKC_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:18:04.761042+00:00
-- url     : https://prove2.me/submissions/ac76bf2c-2cf7-4b56-8d19-22a7558efd00

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Theorems.hex_00.hex_86.Thm_GlobalTheory_TensorHW_same_refl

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
theorem _root_.solution (c : Ix p q → ℂ) : IsKC (Matrix.diagonal c : Mat p q) := by
  intro a b hab
  rw [Matrix.diagonal_apply, if_neg]
  rintro rfl
  exact hab (same_refl a)
end GlobalTheory.TensorHW
