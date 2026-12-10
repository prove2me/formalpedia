-- Prove2me | Definitions.hex_c9.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassContractionTangentEqTorsorCocycleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassContractionTangentEqTorsorCocycleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T15:48:00.735729+00:00
-- url     : https://prove2.me/theorems/c92e1c90-bd82-5318-a074-9912c7516213
-- title:
--   Chern Class Contraction Tangent Eq Torsor Cocycle Statement
-- statement:
--   Definitions and structural lemmas for Chern Class Contraction Tangent Eq Torsor Cocycle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernClassContractionTangentEqTorsorCocycleStatement.lean

import Mathlib
import Definitions.hex_10.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassContractionTangentEqTorsorCocycle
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


