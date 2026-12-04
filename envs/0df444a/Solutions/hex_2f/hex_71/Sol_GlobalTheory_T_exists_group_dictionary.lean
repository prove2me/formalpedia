-- Prove2me | solution 1 for GlobalTheory.T.exists_group_dictionary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:42:37.482999+00:00
-- url     : https://prove2.me/submissions/c74d9cd7-afd4-4477-9e14-9935ef678090

import Mathlib
import Definitions.hex_72.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsGroupDictionary
import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_aa.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsGroupDictionaryStatement
import Theorems.hex_e6.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_groupDict_nonempty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Type) [Fintype Ψ] (j j' n g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (H : Host E) (F : UnivFam E Ψ j j' n g Λ), Nonempty (GroupDict F) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cusp.Dict.groupDict_nonempty | exact GlobalTheory.CompanionTheory.Ar.Cusp.Dict.groupDict_nonempty | (intros; apply GlobalTheory.CompanionTheory.Ar.Cusp.Dict.groupDict_nonempty <;> assumption)
end _root_.GlobalTheory.T
