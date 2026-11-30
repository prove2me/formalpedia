-- Prove2me | solution 1 for UpperTheory.PicD.Data.un_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:10:07.63742+00:00
-- url     : https://prove2.me/submissions/c2575381-a9f3-4488-a03b-40c59c9164a5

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
theorem _root_.solution {R : Type} [CommRing R] (u v : Rˣ) : P.un (u * v) = P.un u + P.un v :=
  map_add (P.ι (CommRingCat.of R)) (Additive.ofMul u) (Additive.ofMul v)
end UpperTheory.PicD.Data
