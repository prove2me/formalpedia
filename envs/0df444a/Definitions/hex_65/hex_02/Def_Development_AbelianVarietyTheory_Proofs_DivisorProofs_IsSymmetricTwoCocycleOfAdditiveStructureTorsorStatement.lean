-- Prove2me | Definitions.hex_65.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricTwoCocycleOfAdditiveStructureTorsorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricTwoCocycleOfAdditiveStructureTorsorStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T13:41:15.860639+00:00
-- url     : https://prove2.me/theorems/6502d458-70e4-5cdb-9a3a-66b72b8701d6
-- title:
--   Is Symmetric Two Cocycle Of Additive Structure Torsor Statement
-- statement:
--   Definitions and structural lemmas for Is Symmetric Two Cocycle Of Additive Structure Torsor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSymmetricTwoCocycleOfAdditiveStructureTorsorStatement.lean

import Mathlib
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricTwoCocycleOfAdditiveStructureTorsor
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


