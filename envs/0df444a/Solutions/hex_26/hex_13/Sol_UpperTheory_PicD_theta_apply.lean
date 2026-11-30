-- Prove2me | solution 1 for UpperTheory.PicD.theta_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:58:45.381323+00:00
-- url     : https://prove2.me/submissions/a027478c-2f2a-430e-b46b-f39ba9aa2fa2

import Mathlib
import Definitions.hex_4f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueBaseChangeEqOfMem
import Definitions.hex_78.hex_bd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct
noncomputable section
open UpperTheory UpperTheory.PicD
variable (A C : Type) [CommRing A] [CommRing C] [Algebra A C]
variable {A C}
namespace UpperTheory.PicD
theorem _root_.solution (g : C ⊗[A] C) (b : C) : theta g b = b • g := rfl
end UpperTheory.PicD
