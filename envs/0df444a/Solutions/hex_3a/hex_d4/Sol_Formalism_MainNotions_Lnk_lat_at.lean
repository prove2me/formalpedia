-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.lat_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:21:29.239646+00:00
-- url     : https://prove2.me/submissions/f9cfeaa5-bf1f-4f0f-b167-77b8edd203c4

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_9f.hex_d1.Thm_Formalism_BasicNotions_bridge_dual_mu_holds
import Theorems.hex_5b.hex_fc.Thm_Formalism_LFunctionChainParameters_MatrixLatticeEstimates_slope_le_max_slope


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (D : D7) (hR : D.RRFull) (hN : D.NuFull) (hr : ∀ u, 0 < (D.div.Nu u).rank)
    (hrr : 0 < D.div.RR.rank) : Lat_at D := by
  refine ⟨fun u => ⟨hr u, ?_⟩, ?_⟩
  · have hc : 0 < Fintype.card (D.div.Nu u).ι := by
      have h1 := hr u
      unfold HLat.rank Formalism.HN.rkK at h1
      rw [(hN u).2, finrank_top, Module.finrank_eq_card_basis (D.div.Nu u).b] at h1
      exact h1
    exact Formalism.LFunctionChainParameters.MatrixLatticeEstimates.slope_le_max_slope (D.div.Nu u).b (D.div.Nu u).X (D.div_good.2 u) (D.div.Nu u).L
      (hN u).1 (hN u).2 hc
  · exact bridge_dual_mu_holds D.what₂.LL D.div.RR ⟨D.div_good.1, hR.1, hR.2⟩ hrr
end Formalism.MainNotions.Lnk
