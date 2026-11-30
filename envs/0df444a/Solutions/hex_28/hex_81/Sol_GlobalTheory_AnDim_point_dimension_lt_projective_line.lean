-- Prove2me | solution 1 for GlobalTheory.AnDim.point_dimension_lt_projective_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:17:05.269607+00:00
-- url     : https://prove2.me/submissions/839ab3b1-f1f0-4d30-8d10-1c194c9ec060

import Mathlib
import Definitions.hex_fe.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsAnalyticSubset
import Definitions.hex_d5.hex_d0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LogResolutionProjectiveLine_09840aae280abe50
import Definitions.hex_d2.hex_bf.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointDimensionLtProjectiveLine_f9cea2a23bf32842
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_AnDim_analyticDim_univ
import Theorems.hex_ec.hex_cf.Thm_GlobalTheory_AnDim_analyticDim_singleton_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt Filter Topology
noncomputable section
open GlobalTheory.AnDim
variable {d : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.AnDim
theorem _root_.solution (x : OnePoint ℂ) :
    analyticDim p1 (Set.univ ∩ {x}) < analyticDim p1 Set.univ := by
  rw [Set.univ_inter, analyticDim_univ]
  exact (analyticDim_singleton_le p1 x).trans_lt (by exact_mod_cast Nat.zero_lt_one)
end GlobalTheory.AnDim
