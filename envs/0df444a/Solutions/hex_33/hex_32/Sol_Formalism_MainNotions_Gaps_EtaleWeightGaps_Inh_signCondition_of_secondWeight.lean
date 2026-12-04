-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.signCondition_of_secondWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:07:39.948989+00:00
-- url     : https://prove2.me/submissions/d92967da-9010-42bd-bff3-a637373f5ed2

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop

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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
variable {j : ℕ} (τ0 : D.what₂.Tau) {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution {w2 : WeightFamilies.Wt D j} (hg : IsG2 wL wF w2)
    (hs : (wL.aP τ0 (lastP D j) : ℤ) * wF.n < (wL.n : ℤ) * wF.aP τ0 (lastP D j)) :
    SgOf τ0 (wL.aP τ0 (lastP D j)) wL.n j w2 := by
  unfold SgOf
  obtain ⟨h1, h2, -⟩ := hg
  have a := h2 τ0 (lastP D j)
  have a' : (w2.aP τ0 (lastP D j) : ℤ) + wF.aP τ0 (lastP D j) = (WeightFamilies.dimY D j + 4) * wL.aP τ0 (lastP D j) := by
    exact_mod_cast a
  have b' : (w2.n : ℤ) + wF.n = (WeightFamilies.dimY D j + 4) * wL.n := by exact_mod_cast h1
  have e1 : (w2.aP τ0 (lastP D j) : ℤ) = (WeightFamilies.dimY D j + 4) * wL.aP τ0 (lastP D j) - wF.aP τ0 (lastP D j) := by linarith
  have e2 : (w2.n : ℤ) = (WeightFamilies.dimY D j + 4) * wL.n - wF.n := by linarith
  rw [e1, e2]; nlinarith
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
