-- Prove2me | Definitions.hex_ef.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleCotangentValueSubOfCoboundaryAStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleCotangentValueSubOfCoboundaryAStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T09:48:39.252117+00:00
-- url     : https://prove2.me/theorems/ef4e3517-eb0c-52db-b9da-72d0912c3364
-- title:
--   Crystalline Cocycle Cotangent Value Sub Of Coboundary AStatement
-- statement:
--   Definitions and structural lemmas for Crystalline Cocycle Cotangent Value Sub Of Coboundary AStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineCocycleCotangentValueSubOfCoboundaryAStatement.lean

import Mathlib
import Definitions.hex_45.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleCotangentValueSubOfCoboundaryA
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory


