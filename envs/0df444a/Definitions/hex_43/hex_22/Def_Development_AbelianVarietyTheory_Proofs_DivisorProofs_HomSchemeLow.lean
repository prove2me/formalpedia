-- Prove2me | Definitions.hex_43.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomSchemeLow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomSchemeLow
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:24:09.31648+00:00
-- url     : https://prove2.me/theorems/43220749-ef2a-554e-9642-18b8a141404b
-- title:
--   Hom Scheme Low
-- statement:
--   Definitions and structural lemmas for Hom Scheme Low, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomSchemeLow.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_00.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyModuliOfRankZeroStatement
import Definitions.hex_74.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShimuraObjectPullbackCompCancelStatement
import Definitions.hex_85.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapUniqueOfNilpotentNilradicalStatement
import Definitions.hex_74.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionShimuraObjectAbelianSchStatement
import Definitions.hex_33.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorObjDualRepresents
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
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
noncomputable section
namespace GlobalTheory.UCanonHom
end GlobalTheory.UCanonHom


