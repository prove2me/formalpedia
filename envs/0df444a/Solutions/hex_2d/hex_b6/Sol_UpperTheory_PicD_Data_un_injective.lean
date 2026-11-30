-- Prove2me | solution 1 for UpperTheory.PicD.Data.un_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:18:32.880646+00:00
-- url     : https://prove2.me/submissions/34bad7c3-ef23-4ee7-95c6-ea4a4c53b98f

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
open UpperTheory.PicD.Data
variable (P : Data)
namespace UpperTheory.PicD.Data
theorem _root_.solution {R : Type} [CommRing R] : Function.Injective (P.un (R := R)) :=
  fun _ _ h => Additive.ofMul.injective (P.ι_inj _ h)
end UpperTheory.PicD.Data
