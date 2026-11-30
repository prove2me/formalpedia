-- Prove2me | solution 1 for GlobalTheory.exists_isCompl_isFullyInvariant_sum_images
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:50:11.907862+00:00
-- url     : https://prove2.me/submissions/5c51398b-2c00-426c-affa-229bfee7b9e3

import Mathlib
import Definitions.hex_7e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleEquivariantProjection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Submodule
namespace GlobalTheory
theorem _root_.solution (R : Type) [Ring R] (M : Type) [AddCommGroup M]
    [Module R M] [IsSemisimpleModule R M] (x₀ : M) :
    ∃ C : Submodule R M, IsCompl (⨆ f : (R ∙ x₀) →ₗ[R] M, LinearMap.range f) C ∧
      C.IsFullyInvariant := by
  set Mξ : Submodule R M := ⨆ f : (R ∙ x₀) →ₗ[R] M, LinearMap.range f with hMξ
  have hinv : Mξ.IsFullyInvariant := by
    intro g
    refine iSup_le fun f => ?_
    rw [← Submodule.map_le_iff_le_comap, ← LinearMap.range_comp]
    exact le_iSup (fun f : (R ∙ x₀) →ₗ[R] M => LinearMap.range f) (g ∘ₗ f)
  let e := (OrderIso.setIsotypicComponents (R := R) (M := M))
  let m : fullyInvariantSubmodule R M := ⟨Mξ, hinv⟩
  let c : fullyInvariantSubmodule R M := e (e.symm m)ᶜ
  have h1 : IsCompl (e (e.symm m)) c := (e.isCompl_iff).mp isCompl_compl
  rw [e.apply_symm_apply] at h1
  refine ⟨c.1, ?_, c.2⟩
  constructor
  · rw [disjoint_iff]
    exact congrArg Subtype.val h1.inf_eq_bot
  · rw [codisjoint_iff]
    exact congrArg Subtype.val h1.sup_eq_top
end GlobalTheory
