-- Prove2me | Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetryCubicalBundleOfDenseAbelianNormalBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetryCubicalBundleOfDenseAbelianNormalBase
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:32:55.516528+00:00
-- url     : https://prove2.me/theorems/913c04fb-9fbd-5036-9431-ee276a6e42a0
-- title:
--   Symmetry Cubical Bundle Of Dense Abelian Normal Base
-- statement:
--   Definitions and structural lemmas for Symmetry Cubical Bundle Of Dense Abelian Normal Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetryCubicalBundleOfDenseAbelianNormalBase.lean

import Mathlib
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCubicalRigidifiedExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymCubDense
open GlobalTheory.UU
end GlobalTheory.SymCubDense


