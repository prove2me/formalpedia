-- Prove2me | Definitions.hex_7a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirigidifiedBundleTranslationInvariantFirstFacto
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirigidifiedBundleTranslationInvariantFirstFacto
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:19:23.694689+00:00
-- url     : https://prove2.me/theorems/7a6c5c82-3faa-5fb2-90f4-01687d298be9
-- title:
--   Birigidified Bundle Translation Invariant First Facto
-- statement:
--   Definitions and structural lemmas for Birigidified Bundle Translation Invariant First Facto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BirigidifiedBundleTranslationInvariantFirstFacto.lean

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_9c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearisationInvariantRigidifiedBundle
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_32.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TheoremOfCubeAbelianSchemeOverArbitraryBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CechPic
namespace GlobalTheory.TranslFst
end GlobalTheory.TranslFst


