-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.baseChangeIso_inv_baseChangeMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:27:54.97285+00:00
-- url     : https://prove2.me/submissions/9da22a49-d4a7-4969-a736-b062a55af577

import Mathlib
import Definitions.hex_dc.hex_0c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjBaseChangeTwist
import Definitions.hex_4f.hex_05.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjBaseChangeEmbed
import Theorems.hex_80.hex_4e.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isPullback_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ} {Y : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution :
    (baseChangeIso A B n).inv ≫ baseChangeMap A B n = pullback.fst _ _ :=
  (isPullback_baseChange A B n).isoPullback_inv_fst
end GroundTheory.Arith.SchemeCoh.ProjSpace
