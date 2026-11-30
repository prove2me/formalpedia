-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Conn.isWeaklyRegularPairMod_one_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:25:53.067538+00:00
-- url     : https://prove2.me/submissions/6412f573-4c16-4c90-8d07-a6523ef58b4e

import Mathlib
import Definitions.hex_4f.hex_7e.Def_ReciprocityTheory_CommutativeAlgebra_ChainConnInDim
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
import Definitions.hex_dd.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_IsWeaklyRegularPairModOneLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.Conn
namespace UpperTheory.V.AlgebraTools.Conn
theorem _root_.solution {A : Type} [CommRing A] (J : Ideal A) (v : A) : Reg2 J 1 v :=
  ⟨fun a h => by simpa using h, fun a _ => by simp⟩
end UpperTheory.V.AlgebraTools.Conn
