-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.IsAnalyticUniformization.eventually_ptY_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:29:18.244896+00:00
-- url     : https://prove2.me/submissions/02124eb6-0ba7-4ece-b2a7-ec5a1bf6db09

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
import Theorems.hex_11.hex_18.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_two_mul_mem_of_ptY_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}
namespace GroundTheory.Global.Elliptic
namespace IsAnalyticUniformization
theorem _root_.solution (hg : IsAnalyticUniformization L.lattice g) :
    ∀ᶠ z in codiscrete ℂ, ptY (g z) ≠ 0 := by
  filter_upwards [eventually_affine (eventually_notMem_lattice L) two_ne_zero 0] with z hz hY
  rw [add_zero] at hz
  have hz' : z ∉ L.lattice := fun h ↦ hz (by rw [two_mul]; exact add_mem h h)
  exact hz (hg.two_mul_mem_of_ptY_eq_zero hz' hY)
end IsAnalyticUniformization
end GroundTheory.Global.Elliptic
