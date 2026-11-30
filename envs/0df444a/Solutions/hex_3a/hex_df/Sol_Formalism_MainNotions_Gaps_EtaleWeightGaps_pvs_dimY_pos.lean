-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.pvs_dimY_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:47:37.517431+00:00
-- url     : https://prove2.me/submissions/0c524be1-cc94-4e87-8dfb-7caac6c1dd35

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_4b.hex_f2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_QuotientParamNonneg
import Definitions.hex_f3.hex_67.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PvsDimYPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (D : D7) {j : ℕ} (h1 : 1 ≤ j) : 1 ≤ WeightFamilies.dimY D j := by
  have hk := D.R.m_add_three_le_k
  have hm := D.R.two_le_m
  have hf : 1 ≤ D.R.f := by
    have h0 : 0 < D.R.n := D.R.toFrame.ord_pos
    have h2 : D.R.f = 2 * D.R.n := rfl
    omega
  have hp : 3 ≤ (D.R.sigW j).1 := by
    show 3 ≤ D.R.k + j - 1
    omega
  have h2 : 1 ≤ (D.R.sigW j).1 * ((D.R.sigW j).1 - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    exact Nat.mul_le_mul (by omega) (by omega)
  unfold WeightFamilies.dimY
  exact Nat.mul_pos hf (by omega)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
