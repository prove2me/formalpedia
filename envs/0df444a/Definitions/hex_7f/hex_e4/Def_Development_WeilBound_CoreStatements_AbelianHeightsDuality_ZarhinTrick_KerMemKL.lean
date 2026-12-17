-- Prove2me | Definitions.hex_7f.hex_e4.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_KerMemKL
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_KerMemKL
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:28:54.311622+00:00
-- url     : https://prove2.me/theorems/7fe40c12-98e5-5116-b055-5ee7e45617be
-- title:
--   Ker Mem KL
-- statement:
--   Definitions and structural lemmas for Ker Mem KL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ZarhinTrick/KerMemKL.lean

import Definitions.hex_16.hex_54.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_FibLamC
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
end PositivityTheory.PrwZar.Z2


