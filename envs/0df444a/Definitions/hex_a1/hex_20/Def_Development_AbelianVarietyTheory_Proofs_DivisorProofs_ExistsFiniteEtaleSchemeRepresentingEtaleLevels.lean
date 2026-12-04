-- Prove2me | Definitions.hex_a1.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleSchemeRepresentingEtaleLevels
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleSchemeRepresentingEtaleLevels
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T03:14:31.554486+00:00
-- url     : https://prove2.me/theorems/a12020f4-29fd-51c0-8644-12da4195fc71
-- title:
--   Exists Finite Etale Scheme Representing Etale Levels
-- statement:
--   Definitions and structural lemmas for Exists Finite Etale Scheme Representing Etale Levels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteEtaleSchemeRepresentingEtaleLevels.lean

import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_45.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalPointTrivial
import Definitions.hex_d6.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatTorsionSubgroup
import Definitions.hex_90.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSubgroupUniversal
import Definitions.hex_05.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleTorsionSubgroupUniversal
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLevelKernelUniversal
import Definitions.hex_71.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenCondInjectiveGeomStatement
import Definitions.hex_28.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenCondOntoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
namespace GlobalTheory.UPel.HT.EtLev
end GlobalTheory.UPel.HT.EtLev


