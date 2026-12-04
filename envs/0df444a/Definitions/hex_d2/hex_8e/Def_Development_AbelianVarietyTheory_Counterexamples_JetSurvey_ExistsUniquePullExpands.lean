-- Prove2me | Definitions.hex_d2.hex_8e.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePullExpands
-- name    : Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePullExpands
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:04:39.528937+00:00
-- url     : https://prove2.me/theorems/d28e7ff9-a163-565a-bb60-9a459ff334e0
-- title:
--   Exists Unique Pull Expands
-- statement:
--   Definitions and structural lemmas for Exists Unique Pull Expands, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ExistsUniquePullExpands.lean

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_5e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEInst
import Definitions.hex_8e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MixedCrossIdentityGenericFibre
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_e1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionCommutesPullbackCmEndoFourLe
import Definitions.hex_80.hex_41.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionPullbackSourceLevelOne
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.PullEveryLevel
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
section
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {H : Geo.Tor.Host E}
  {t : Geo.Tor.SAB H (Spec (CommRingCat.of V))}
end
end GlobalTheory.PullEveryLevel


