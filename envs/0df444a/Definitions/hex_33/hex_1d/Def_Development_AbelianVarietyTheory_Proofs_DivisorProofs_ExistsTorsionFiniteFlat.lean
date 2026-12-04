-- Prove2me | Definitions.hex_33.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionFiniteFlat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionFiniteFlat
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:59:38.094811+00:00
-- url     : https://prove2.me/theorems/331df118-50c4-5ac0-92de-05043e908c22
-- title:
--   Exists Torsion Finite Flat
-- statement:
--   Definitions and structural lemmas for Exists Torsion Finite Flat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionFiniteFlat.lean

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_d3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelsOfChain
import Definitions.hex_8e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteAndFlatMulAbelianScheme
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
namespace GlobalTheory.IwLevel.HTTorsionFF
end GlobalTheory.IwLevel.HTTorsionFF


