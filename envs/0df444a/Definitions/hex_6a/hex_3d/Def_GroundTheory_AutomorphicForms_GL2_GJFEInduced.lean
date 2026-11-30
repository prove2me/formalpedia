-- Prove2me | Definitions.hex_6a.hex_3d.Def_GroundTheory_AutomorphicForms_GL2_GJFEInduced
-- name    : GroundTheory_AutomorphicForms_GL2_GJFEInduced
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:55:49.48613+00:00
-- url     : https://prove2.me/theorems/6a3dee18-f85a-4417-abc7-00ad59a2952c
-- title:
--   GJFEInduced
-- statement:
--   Definitions and structural lemmas for GJFEInduced, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInduced.lean

import Mathlib
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
namespace GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
variable (β) in

def leviMeasure (ψ : AddChar F Circle) : Measure (levi F n β) :=
  haarLevi β (leviCoordMeasure β ψ)
instance (ψ : AddChar F Circle) : (leviMeasure β ψ).IsHaarMeasure := by
  unfold leviMeasure
  infer_instance
end GodementJacquet
end GroundTheory.Automorphic


