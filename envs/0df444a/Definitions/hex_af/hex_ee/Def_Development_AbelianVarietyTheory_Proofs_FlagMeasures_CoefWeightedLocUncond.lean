-- Prove2me | Definitions.hex_af.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefWeightedLocUncond
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefWeightedLocUncond
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T17:05:21.190716+00:00
-- url     : https://prove2.me/theorems/afeee7e9-2daf-59bc-8034-b995114129f0
-- title:
--   Coef Weighted Loc Uncond
-- statement:
--   Definitions and structural lemmas for Coef Weighted Loc Uncond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoefWeightedLocUncond.lean

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_c8.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefLoc
import Theorems.hex_40.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_coefWeightedLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.Sloc.CoefWeighted
theorem coefWeightedLoc_uncond : Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc :=
  ReciprocityTheory.ChartRestriction.DS.coefWeightedLoc
instance : Fact (Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc) := ⟨coefWeightedLoc_uncond⟩
end GlobalTheory.Sloc.CoefWeighted


