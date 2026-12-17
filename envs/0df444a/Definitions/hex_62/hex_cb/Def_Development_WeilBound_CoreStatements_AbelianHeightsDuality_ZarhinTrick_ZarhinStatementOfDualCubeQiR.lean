-- Prove2me | Definitions.hex_62.hex_cb.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_ZarhinStatementOfDualCubeQiR
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_ZarhinStatementOfDualCubeQiR
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:53:56.855093+00:00
-- url     : https://prove2.me/theorems/62cb677a-52f2-5254-9837-386e7361d5f4
-- title:
--   Zarhin Statement Of Dual Cube Qi R
-- statement:
--   Definitions and structural lemmas for Zarhin Statement Of Dual Cube Qi R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ZarhinTrick/ZarhinStatementOfDualCubeQiR.lean

import Mathlib
import Definitions.hex_9f.hex_ec.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_PolQuasiInverse
import Definitions.hex_7b.hex_99.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_OneCompPrj
import Definitions.hex_64.hex_f7.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_IsLBZb
import Definitions.hex_88.hex_94.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_FibLam
import Definitions.hex_7c.hex_b8.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_KLiftSqToBase
import Definitions.hex_aa.hex_af.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_FibAmple
import Definitions.hex_47.hex_4e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_ExistsQuat
import Definitions.hex_95.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelAmpleOfCls
import Definitions.hex_c9.hex_df.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiDefs
import Definitions.hex_53.hex_c7.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiIsMonHomIdPow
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
namespace PositivityTheory.PrwZar
end PositivityTheory.PrwZar


