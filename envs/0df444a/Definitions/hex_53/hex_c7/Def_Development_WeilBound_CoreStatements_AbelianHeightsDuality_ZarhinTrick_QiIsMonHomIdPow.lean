-- Prove2me | Definitions.hex_53.hex_c7.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiIsMonHomIdPow
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiIsMonHomIdPow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:27:21.365459+00:00
-- url     : https://prove2.me/theorems/53c7f0dc-f3c1-5e11-a2e3-53cf741decd2
-- title:
--   Qi Is Mon Hom Id Pow
-- statement:
--   Definitions and structural lemmas for Qi Is Mon Hom Id Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ZarhinTrick/QiIsMonHomIdPow.lean

import Definitions.hex_c9.hex_df.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiDefs
import Definitions.hex_79.hex_9f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_KilledAnyOf
import Definitions.hex_74.hex_64.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiCore
import Definitions.hex_db.hex_25.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_PolFibreIsogAny
import Definitions.hex_f3.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteOfFiniteFibresStatement
import Definitions.hex_52.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfFibresFiniteStatement
import Definitions.hex_93.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFiniteFlatStatement
import Definitions.hex_95.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorThroughFiniteFlatStatement
import Definitions.hex_9b.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpiOfFiniteFlatStatement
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
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
namespace PositivityTheory.PrwZar
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Ar.GR
end PositivityTheory.PrwZar


