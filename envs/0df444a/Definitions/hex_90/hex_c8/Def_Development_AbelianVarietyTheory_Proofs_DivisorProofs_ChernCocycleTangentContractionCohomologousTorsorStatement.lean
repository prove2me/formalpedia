-- Prove2me | Definitions.hex_90.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCocycleTangentContractionCohomologousTorsorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCocycleTangentContractionCohomologousTorsorStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T11:46:05.033807+00:00
-- url     : https://prove2.me/theorems/90c8f381-95fc-5094-9221-9c4d79ef873b
-- title:
--   Chern Cocycle Tangent Contraction Cohomologous Torsor Statement
-- statement:
--   Definitions and structural lemmas for Chern Cocycle Tangent Contraction Cohomologous Torsor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernCocycleTangentContractionCohomologousTorsorStatement.lean

import Mathlib
import Definitions.hex_47.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCocycleTangentContractionCohomologousTorsor
import Definitions.hex_b5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCocCocOf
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


