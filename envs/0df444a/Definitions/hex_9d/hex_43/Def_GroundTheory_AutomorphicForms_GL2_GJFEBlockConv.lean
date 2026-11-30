-- Prove2me | Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
-- name    : GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T15:12:49.913122+00:00
-- url     : https://prove2.me/theorems/9d43d069-40c7-5cd6-934b-b7d5dcae73f3
-- title:
--   GJFEBlock Conv
-- statement:
--   Definitions and structural lemmas for GJFEBlock Conv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic
namespace GodementJacquet
open GLnLocal MeasureTheory Measure Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable (m) in

structure IsCentralCoeff (α : ℂ) (c : GL (Fin m) F → ℂ) : Prop where
  continuous : Continuous c
  ne_zero : α ≠ 0
  mul_left : ∀ g, c (centralUnif F m * g) = α * c g
  support : ∃ C : Set (GL (Fin m) F), IsCompact C ∧
    ∀ g, c g ≠ 0 → ∃ j : ℤ, centralUnif F m ^ j * g ∈ C
namespace IsCentralCoeff
variable {α : ℂ} {c : GL (Fin m) F → ℂ}
end IsCentralCoeff
section Integrals
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)] [NeZero m] {α : ℂ}
  {c : GL (Fin m) F → ℂ}
end Integrals
end GodementJacquet
end GroundTheory.Automorphic


