-- Prove2me | Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
-- name    : V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T16:07:43.919312+00:00
-- url     : https://prove2.me/theorems/e548e26a-f49e-59e8-b657-b2188575845c
-- title:
--   Optimizer Radius
-- statement:
--   Definitions and structural lemmas for Optimizer Radius, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Theorems.hex_ab.hex_d4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_sigma_injective_below

set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
noncomputable def uniformSignedPoint (data : LowerCompletionData p d T)
    (a : ℝ) : Point d :=
  (Finset.range T).sum fun i =>
    (a * data.xi i) • coordinateUnit (data.sigma i)
noncomputable def averageDirection (data : LowerCompletionData p d T) : Point d :=
  uniformSignedPoint data (1 / T)
def completionSigmaEmbedding (data : LowerCompletionData p d T)
    (hdistinct : ∀ t < T, ∀ s < t, data.sigma s ≠ data.sigma t) :
    Fin T ↪ Fin d where
  toFun i := data.sigma i.val
  inj' := by
    intro i j hij
    apply Fin.ext
    exact sigma_injective_below data hdistinct i.isLt j.isLt hij
noncomputable def completionPerm
    (data₁ data₂ : LowerCompletionData p d T)
    (hdistinct₁ : ∀ t < T, ∀ s < t, data₁.sigma s ≠ data₁.sigma t)
    (hdistinct₂ : ∀ t < T, ∀ s < t, data₂.sigma s ≠ data₂.sigma t) :
    Equiv.Perm (Fin d) :=
  Classical.choose (Equiv.Perm.exists_extending_pair
    (completionSigmaEmbedding data₁ hdistinct₁)
    (completionSigmaEmbedding data₂ hdistinct₂)
    (completionSigmaEmbedding data₁ hdistinct₁).injective
    (completionSigmaEmbedding data₂ hdistinct₂).injective)
noncomputable def completionSign
    (data₁ data₂ : LowerCompletionData p d T) (k : Fin d) : ℝ :=
  if h : ∃ i : Fin T, data₂.sigma i.val = k then
    data₁.xi (Classical.choose h).val * data₂.xi (Classical.choose h).val
  else 1
noncomputable def completionQ
    (data₁ data₂ : LowerCompletionData p d T)
    (hdistinct₁ : ∀ t < T, ∀ s < t, data₁.sigma s ≠ data₁.sigma t)
    (hdistinct₂ : ∀ t < T, ∀ s < t, data₂.sigma s ≠ data₂.sigma t)
    (x : Point d) : Point d := fun k =>
  completionSign data₁ data₂ k *
    x ((completionPerm data₁ data₂ hdistinct₁ hdistinct₂).symm k)
end V7.Stage5AboveTwoLowerS5A2Envelope


