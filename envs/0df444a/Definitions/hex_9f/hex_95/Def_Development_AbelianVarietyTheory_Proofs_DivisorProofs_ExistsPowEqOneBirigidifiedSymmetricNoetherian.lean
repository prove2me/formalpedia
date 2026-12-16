-- Prove2me | Definitions.hex_9f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOneBirigidifiedSymmetricNoetherian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOneBirigidifiedSymmetricNoetherian
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:30:49.057918+00:00
-- url     : https://prove2.me/theorems/9f959a6d-154a-53dc-9106-8a132c0f4b9d
-- title:
--   Exists Pow Eq One Birigidified Symmetric Noetherian
-- statement:
--   Definitions and structural lemmas for Exists Pow Eq One Birigidified Symmetric Noetherian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowEqOneBirigidifiedSymmetricNoetherian.lean

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_87.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKernelDiagonalRestrictionOfSymmetricTrivial
import Definitions.hex_60.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOfLineBundleFiniteFlatSubgroupScheme
import Definitions.hex_99.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsImage
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIdPowEqOneOfIsFiniteOfFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
namespace GlobalTheory.AbDual
end GlobalTheory.AbDual


