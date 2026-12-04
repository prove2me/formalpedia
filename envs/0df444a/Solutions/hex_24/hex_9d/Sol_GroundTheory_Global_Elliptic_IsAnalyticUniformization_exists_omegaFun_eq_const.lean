-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.IsAnalyticUniformization.exists_omegaFun_eq_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:11:25.665341+00:00
-- url     : https://prove2.me/submissions/36cb6da4-7415-449d-b277-22d0fe81a37a

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
import Theorems.hex_f7.hex_b5.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_omegaFun_order_nonneg_of_notMem
import Theorems.hex_c5.hex_7b.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_omegaFun_order_nonneg_of_mem
import Theorems.hex_b5.hex_31.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_meromorphic_omegaFun
import Theorems.hex_b1.hex_67.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_isPeriodic_omegaFun
import Theorems.hex_79.hex_0e.Thm_GroundTheory_Global_Elliptic_exists_eventuallyEq_const_of_meromorphicOrderAt_nonneg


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
    ∃ α : ℂ, omegaFun g =ᶠ[codiscrete ℂ] fun _ ↦ α :=
  exists_eventuallyEq_const_of_meromorphicOrderAt_nonneg L hg.meromorphic_omegaFun hg.isPeriodic_omegaFun
    fun z ↦ by
      by_cases hz : z ∈ L.lattice
      · exact hg.omegaFun_order_nonneg_of_mem hz
      · exact hg.omegaFun_order_nonneg_of_notMem hz
end IsAnalyticUniformization
end GroundTheory.Global.Elliptic
