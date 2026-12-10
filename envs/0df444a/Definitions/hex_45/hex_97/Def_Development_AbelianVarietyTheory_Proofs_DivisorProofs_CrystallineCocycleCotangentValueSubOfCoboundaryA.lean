-- Prove2me | Definitions.hex_45.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleCotangentValueSubOfCoboundaryA
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleCotangentValueSubOfCoboundaryA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T08:37:22.447134+00:00
-- url     : https://prove2.me/theorems/459792e7-b924-5636-8dd5-2e0f358991d5
-- title:
--   Crystalline Cocycle Cotangent Value Sub Of Coboundary A
-- statement:
--   Definitions and structural lemmas for Crystalline Cocycle Cotangent Value Sub Of Coboundary A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineCocycleCotangentValueSubOfCoboundaryA.lean

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PtExt
attribute [local instance] cotOp cotCentral cotTower
end GlobalTheory.PtExt


