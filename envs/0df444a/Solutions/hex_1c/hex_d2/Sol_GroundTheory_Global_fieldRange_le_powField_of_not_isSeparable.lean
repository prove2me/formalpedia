-- Prove2me | solution 1 for GroundTheory.Global.fieldRange_le_powField_of_not_isSeparable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:00:40.71915+00:00
-- url     : https://prove2.me/submissions/93be6a16-a1eb-4ca7-b667-48c83a4001de

import Mathlib
import Definitions.hex_2b.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobenius
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
import Theorems.hex_e7.hex_73.Thm_GroundTheory_Arith_Abelian_le_powField_of_finSepDegree_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] (p : ℕ)
  [hp : Fact p.Prime] [CharP F p]
variable [PerfectRing F p]
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E') (hφ : ¬ φ.IsSeparable) :
    φ.comap.fieldRange ≤ powField E p := by
  have := φ.finiteDimensional
  apply le_powField_of_finSepDegree_lt E p
  exact lt_of_le_of_ne (Field.finSepDegree_le_finrank _ _)
    fun h => hφ ((Field.finSepDegree_eq_finrank_iff _ _).mp h)
end GroundTheory.Global
