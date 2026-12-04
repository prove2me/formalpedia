-- Prove2me | Definitions.hex_8c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteFlatAbelianSchemeHomOfQuasiInverse
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteFlatAbelianSchemeHomOfQuasiInverse
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:22:18.540099+00:00
-- url     : https://prove2.me/theorems/8ceb10a3-c1ce-5c89-b7ed-3b7377db65f5
-- title:
--   Is Finite Flat Abelian Scheme Hom Of Quasi Inverse
-- statement:
--   Definitions and structural lemmas for Is Finite Flat Abelian Scheme Hom Of Quasi Inverse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteFlatAbelianSchemeHomOfQuasiInverse.lean

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_33.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionFiniteFlat
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_1f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatOfIsFiniteOfFlatGeometricFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IsogFiniteFlat
open GlobalTheory.UnramifiedEndFlat GlobalTheory.FiniteEndFlat
end GlobalTheory.IsogFiniteFlat
namespace GlobalTheory.IsogFiniteFlat
end GlobalTheory.IsogFiniteFlat


