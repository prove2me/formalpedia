-- Prove2me | Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:40:40.232352+00:00
-- url     : https://prove2.me/theorems/1953485f-0a67-5ebb-aaee-040f256522e6
-- title:
--   Facts DS
-- statement:
--   Definitions and structural lemmas for Facts DS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/WeightedGaugeFactors/FactsDS.lean

import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_72.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_BesselNVG
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_c8.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefLoc
import Definitions.hex_2a.hex_8f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_Closed
import Definitions.hex_a1.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_DecLow
import Definitions.hex_80.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalClosed
import Definitions.hex_15.hex_b5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HWExists
import Theorems.hex_3d.hex_e0.Thm_ReciprocityTheory_ChartRestriction_DS_HW_highest_weight_exists
import Theorems.hex_d2.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_DecLow_decLow
import Theorems.hex_63.hex_24.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TopClosed_besselNVG
import Theorems.hex_40.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_coefWeightedLoc
import Theorems.hex_e8.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_discrete_series_unique_large_gap
import Theorems.hex_ea.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_dsExistsG_closed
import Theorems.hex_6b.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_final_HCMultDSG
import Theorems.hex_04.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_final_deg_DSUniqG
import Theorems.hex_e2.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_final_lowKMultOneG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.L2.SG.OwnFacts
open Formalism.MainNotions Formalism.MainNotions.S
instance factCoefWeightedLoc : Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc := ⟨ReciprocityTheory.ChartRestriction.DS.coefWeightedLoc⟩
instance factBesselNVGap : Fact Formalism.L2.SG.SplitPrimeNormLemmas.BesselNVGap := ⟨ReciprocityTheory.ChartRestriction.DS.Lap.TopClosed.besselNVG⟩
instance factBesselNVG : Fact Formalism.L2.SG.LitS.PfNVG.BesselNVG := ⟨ReciprocityTheory.ChartRestriction.DS.Lap.TopClosed.besselNVG⟩
instance factDecLow : Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow :=
  ⟨fun k r hk ε lam h H _ _ _ σ hlam hDS hgap hh P hP w₁ w₂ h₁ h₂ =>
    ReciprocityTheory.ChartRestriction.DS.Lap.DecLow.decLow k r hk ε lam h H σ hlam hDS hgap hh P hP w₁ w₂ h₁ h₂⟩
instance factExists : Fact DiscreteSeriesWeylDimension.DiscreteSeriesExistsG := ⟨by
  intro n ε lam hp h hg hthr
  obtain ⟨H, i1, i2, σ, hσ, -⟩ := ReciprocityTheory.ChartRestriction.DS.dsExistsG_closed n ε lam hp h hg hthr
  exact ⟨H, i1, i2, σ, hσ⟩⟩
instance factMultOne : Fact DiscreteSeriesWeylDimension.LowKMultOneG := ⟨ReciprocityTheory.ChartRestriction.DS.final_lowKMultOneG⟩
instance factUniq : Fact BridgeLemma₂.deg_DSUniqG := ⟨ReciprocityTheory.ChartRestriction.DS.final_deg_DSUniqG⟩
instance factDiscreteSeriesUnique : Fact LeviCoordinates.DiscreteSeriesUniqueBesselGapped := ⟨ReciprocityTheory.ChartRestriction.DS.discrete_series_unique_large_gap⟩
instance factHCMult : Fact BridgeCPX.HCMultDSG := ⟨ReciprocityTheory.ChartRestriction.DS.final_HCMultDSG⟩
instance factHighestWeight : Fact DiscreteSeriesWeylDimension.HighestWeightExists :=
  ⟨fun k u h => ReciprocityTheory.ChartRestriction.DS.HW.highest_weight_exists k u h⟩
end Formalism.L2.SG.OwnFacts


