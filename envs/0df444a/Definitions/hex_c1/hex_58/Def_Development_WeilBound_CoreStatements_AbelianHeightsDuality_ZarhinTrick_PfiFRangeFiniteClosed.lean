-- Prove2me | Definitions.hex_c1.hex_58.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_PfiFRangeFiniteClosed
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_PfiFRangeFiniteClosed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:33:10.218498+00:00
-- url     : https://prove2.me/theorems/c1584344-8a80-53e2-94dc-a800513d6d9f
-- title:
--   Pfi FRange Finite Closed
-- statement:
--   Definitions and structural lemmas for Pfi FRange Finite Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ZarhinTrick/PfiFRangeFiniteClosed.lean

import Definitions.hex_c9.hex_df.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiDefs
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase (IsPrincipalPol sqToBase toBase)
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
namespace PositivityTheory.PrwZar.Z2
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
end PositivityTheory.PrwZar.Z2


