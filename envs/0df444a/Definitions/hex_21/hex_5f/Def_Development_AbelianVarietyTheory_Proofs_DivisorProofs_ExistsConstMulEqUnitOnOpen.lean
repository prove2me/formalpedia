-- Prove2me | Definitions.hex_21.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqUnitOnOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqUnitOnOpen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:32:33.865308+00:00
-- url     : https://prove2.me/theorems/215fe5ea-ee13-55ae-be02-9051ed078a07
-- title:
--   Exists Const Mul Eq Unit On Open
-- statement:
--   Definitions and structural lemmas for Exists Const Mul Eq Unit On Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstMulEqUnitOnOpen.lean

import Mathlib
import Definitions.hex_f1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToStkACv
import Definitions.hex_2f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqUnit
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.MBX GlobalTheory.MBEx
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.OpenPartUnit
section General
variable {X Y Y' G B Z : Scheme.{0}}
end General
end GlobalTheory.OpenPartUnit


