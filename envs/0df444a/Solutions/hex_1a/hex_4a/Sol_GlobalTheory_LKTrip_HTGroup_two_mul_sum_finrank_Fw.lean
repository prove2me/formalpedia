-- Prove2me | solution 1 for GlobalTheory.LKTrip.HTGroup.two_mul_sum_finrank_Fw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:16:25.70386+00:00
-- url     : https://prove2.me/submissions/2458592c-4471-4cea-8116-d970ad4acca1

import Mathlib
import Definitions.hex_42.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CokLen
import Definitions.hex_e7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgEquivExtendingPadicAlgCl
import Theorems.hex_51.hex_5b.Thm_GlobalTheory_LKTrip_HTGroup_sum_finrank_Fw_eq_finrank_Kq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open scoped Classical
open GlobalTheory GlobalTheory.LKTrip
namespace GlobalTheory.LKTrip
namespace HTGroup
theorem _root_.solution (p : ℕ) [Fact p.Prime] (G : HTGroup p) :
    2 * ∑ w : Fin G.m, Module.finrank ℚ_[p] (G.Fw w) = Module.finrank ℚ G.F := by
  rw [G.sum_finrank_Fw_eq_finrank_Kq, ← G.hKq.1]
  exact Module.finrank_mul_finrank ℚ G.Kq G.F
end HTGroup
end GlobalTheory.LKTrip
