-- Prove2me | Definitions.hex_f5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsClosureGenericCorrespondenceFst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsClosureGenericCorrespondenceFst
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T07:37:18.795112+00:00
-- url     : https://prove2.me/theorems/f5e27e01-9ef8-5b6d-a212-b8f514352c25
-- title:
--   Finite Points Closure Generic Correspondence Fst
-- statement:
--   Definitions and structural lemmas for Finite Points Closure Generic Correspondence Fst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePointsClosureGenericCorrespondenceFst.lean

import Mathlib
import Definitions.hex_2d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogTarget
import Definitions.hex_16.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSectionOverOrdinaryLocusStatement
import Definitions.hex_44.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPIsogenyTargetOfDvrSpecialisationStatement
import Definitions.hex_18.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPIsogenyTargetOfPointPairFieldExtensionStatement
import Definitions.hex_78.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsAlgClosedEmbeddingsOfFamilyStatement
import Definitions.hex_2d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePIsogenyTargetsAtCharPPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
namespace GlobalTheory.UPel.HT.ES
open GlobalTheory.UPel.HT.ES.CorrQF
end GlobalTheory.UPel.HT.ES


