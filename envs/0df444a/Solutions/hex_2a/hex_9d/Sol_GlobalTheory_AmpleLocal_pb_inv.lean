-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.pb_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:42:02.451449+00:00
-- url     : https://prove2.me/submissions/7f0951fd-c377-4cb9-9e64-ed50b5719974

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_AmpleLocal_pb_apply
import Theorems.hex_2e.hex_81.Thm_GlobalTheory_AmpleLocal_pb_unit
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.AmpleLocal
theorem _root_.solution (h : Y ⟶ Z) (F : Fn Z) : pb h (inv F) = inv (pb h F) := by
  funext y
  show (h.stalkMap y).hom (Ring.inverse (F (h y))) = Ring.inverse (pb h F y)
  by_cases hu : IsUnit (F (h y))
  · refine ((Ring.eq_mul_inverse_iff_mul_eq _ _ _ ((pb_unit h F y).2 hu)).2 ?_).trans (one_mul _)
    rw [pb_apply, ← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
  · rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ (mt (pb_unit h F y).1 hu), map_zero]
end GlobalTheory.AmpleLocal
