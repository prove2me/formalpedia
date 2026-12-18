-- Prove2me | Definitions.hex_ad.hex_87.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_Root
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_Root
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T23:19:22.193316+00:00
-- url     : https://prove2.me/theorems/ad877117-ae86-5041-a59b-adcf729f2be5
-- title:
--   Root
-- statement:
--   Definitions and structural lemmas for Root, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/Root.lean

import Definitions.hex_a8.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_OneLeft
import Definitions.hex_78.hex_61.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_Transl
import Definitions.hex_b6.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_FromSpecEv
import Definitions.hex_b0.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_FrobRootMor
import Definitions.hex_d2.hex_84.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_RootMor
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructure
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES UpperTheory.Gal.Ord
open scoped TensorProduct


