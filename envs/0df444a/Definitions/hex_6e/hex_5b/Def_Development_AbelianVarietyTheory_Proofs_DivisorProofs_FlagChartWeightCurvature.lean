-- Prove2me | Definitions.hex_6e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvature
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvature
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:01.846938+00:00
-- url     : https://prove2.me/theorems/6e5b6d09-daf9-559b-9f0d-a521355a86e0
-- title:
--   Flag Chart Weight Curvature
-- statement:
--   Definitions and structural lemmas for Flag Chart Weight Curvature, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagChartWeightCurvature.lean

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram Filter Topology
open scoped ComplexOrder ContDiff
noncomputable section
namespace GlobalTheory.VertChart
variable {n : ℕ}
abbrev Up (M : Matrix (Fin n) (Fin n) ℂ) : Prop := M.BlockTriangular id
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι]
section Main
variable {n : ℕ} {U : Set (ι → ℂ)} {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E}
  {π : E → ι → ℂ} {A e : E → Matrix (Fin n) (Fin n) ℂ}
end Main
end GlobalTheory.VertChart


