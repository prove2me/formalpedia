-- Prove2me | Definitions.hex_db.hex_25.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_PolFibreIsogAny
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_PolFibreIsogAny
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:44:46.417168+00:00
-- url     : https://prove2.me/theorems/db25ef75-3d84-5b35-a8ab-90034ca18b57
-- title:
--   Pol Fibre Isog Any
-- statement:
--   Definitions and structural lemmas for Pol Fibre Isog Any, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ZarhinTrick/PolFibreIsogAny.lean

import Definitions.hex_c9.hex_df.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiDefs
import Definitions.hex_7f.hex_e4.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_KerMemKL
import Definitions.hex_c1.hex_58.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_PfiFRangeFiniteClosed
import Definitions.hex_9b.hex_b7.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_SurjOfFiniteDimS
import Definitions.hex_16.hex_54.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_FibLamC
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_ef.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsogenousRetractPolarisedFiniteExt
import Definitions.hex_68.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteClosedSubschemeRepresentsKernelAmpleStatement
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_4d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FlatAndSurjectiveOfSurjectivePointsStatement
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
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Ar.GR
end PositivityTheory.PrwZar.Z2


