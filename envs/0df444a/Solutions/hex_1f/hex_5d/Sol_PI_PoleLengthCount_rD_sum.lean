-- Prove2me | solution 1 for PI.PoleLengthCount.rD_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:48:06.263308+00:00
-- url     : https://prove2.me/submissions/6d31dfdb-8d18-465a-93ba-b4e2ca5637e2

import Definitions.hex_e4.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_RestrictedDerivativeLinear
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
namespace PI.PoleLengthCount
theorem _root_.solution (β : Idx D j G.N →₀ ℕ) {ι : Type*} (s : Finset ι) (f : ι → ↥(HK X la G.w wF)) :
    rD G la β (∑ i ∈ s, f i) = ∑ i ∈ s, rD G la β (f i) :=
  map_sum (rDh G la β) f s
end PI.PoleLengthCount
