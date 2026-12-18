-- Prove2me | Definitions.hex_d6.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecHom
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecHom
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:42:08.678745+00:00
-- url     : https://prove2.me/theorems/d6f5cb5c-595a-5eab-95dc-a250be575258
-- title:
--   Sec Hom
-- statement:
--   Definitions and structural lemmas for Sec Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecHom.lean

import Mathlib
import Definitions.hex_05.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodGens
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_4e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSabMapOfGrpPullbackRespectingActionBundle
import Definitions.hex_b0.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapUniqueOfNilpotentNilradical
import Definitions.hex_93.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SabMapKeepsLevelEtaStatement
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCover
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UCanon.FineAgree
end GlobalTheory.UCanon.FineAgree


