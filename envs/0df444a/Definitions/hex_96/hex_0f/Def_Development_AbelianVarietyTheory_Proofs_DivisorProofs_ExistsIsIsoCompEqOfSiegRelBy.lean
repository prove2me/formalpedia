-- Prove2me | Definitions.hex_96.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsoCompEqOfSiegRelBy
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsoCompEqOfSiegRelBy
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T03:23:17.186571+00:00
-- url     : https://prove2.me/theorems/960fa8e2-ae45-5e5e-a0b3-acde3c192396
-- title:
--   Exists Is Iso Comp Eq Of Sieg Rel By
-- statement:
--   Definitions and structural lemmas for Exists Is Iso Comp Eq Of Sieg Rel By, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsIsoCompEqOfSiegRelBy.lean

import Mathlib
import Definitions.hex_da.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLevelOn
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankAt
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_49.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeQuotientByFiniteTranslations
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_98.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KilledOnGeometricTorsion
import Definitions.hex_ff.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSurjectiveQcPow
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMonHomFactorOfFlatSurjective
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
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
open GlobalTheory.ZM GlobalTheory.SiegelTor
namespace GlobalTheory.UPel.HT.SiegFactor
end GlobalTheory.UPel.HT.SiegFactor
namespace GlobalTheory.UPel.HT
end GlobalTheory.UPel.HT


