-- Prove2me | Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankPartialIntegrationProjection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankPartialIntegrationProjection
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:50:54.670265+00:00
-- url     : https://prove2.me/theorems/a6d5936a-67c3-54d8-9200-10d0839f4d89
-- title:
--   Full Rank Partial Integration Projection
-- statement:
--   Definitions and structural lemmas for Full Rank Partial Integration Projection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankPartialIntegrationProjection.lean

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv MeasureTheory
noncomputable section
namespace GlobalTheory.FibreLinear
variable {k : Type} [Field k] [TopologicalSpace k]
def stack {ρ e d : ℕ} (p : Matrix (Fin ρ) (Fin d) k × Matrix (Fin e) (Fin d) k) : Matrix (Fin (ρ + e)) (Fin d) k :=
  (Matrix.fromRows p.1 p.2).submatrix finSumFinEquiv.symm id
theorem continuous_stack {ρ e d : ℕ} [IsTopologicalRing k] :
    Continuous (stack (k := k) (ρ := ρ) (e := e) (d := d)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold stack
  rcases h : finSumFinEquiv.symm i with a | a
  · simp only [Matrix.submatrix_apply, h, Matrix.fromRows_apply_inl, id]
    exact (continuous_apply_apply a j).comp continuous_fst
  · simp only [Matrix.submatrix_apply, h, Matrix.fromRows_apply_inr, id]
    exact (continuous_apply_apply a j).comp continuous_snd
def stackHomeo (ρ e d : ℕ) [IsTopologicalRing k] :
    Matrix (Fin ρ) (Fin d) k × Matrix (Fin e) (Fin d) k ≃ₜ Matrix (Fin (ρ + e)) (Fin d) k where
  toFun := stack
  invFun Z := (Matrix.toRows₁ (Z.submatrix finSumFinEquiv id), Matrix.toRows₂ (Z.submatrix finSumFinEquiv id))
  left_inv p := by
    ext i j <;> simp [stack, Matrix.toRows₁, Matrix.toRows₂]
  right_inv Z := by
    ext i j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    rcases s with a | a <;> simp [stack, Matrix.toRows₁, Matrix.toRows₂]
  continuous_toFun := continuous_stack
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_pi fun i => continuous_pi fun j => continuous_apply_apply _ _
    · exact continuous_pi fun i => continuous_pi fun j => continuous_apply_apply _ _
end GlobalTheory.FibreLinear
namespace GlobalTheory.FibreLinear
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in

local instance t2Space_of_isNonarchimedeanLocalField' [ValuativeRel k] [IsNonarchimedeanLocalField k] : T2Space k := by
  letI := IsTopologicalAddGroup.rightUniformSpace k
  haveI := isUniformAddGroup_of_addCommGroup (G := k)
  infer_instance
end GlobalTheory.FibreLinear


