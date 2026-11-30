-- Prove2me | solution 2 for GlobalTheory.exists_det_add_mul_one_sub_mul_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:25:26.185029+00:00
-- url     : https://prove2.me/submissions/f12f5f3a-34f7-4565-9b5e-0f6a3ab42580

import Definitions.hex_4a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGLOfSpanRangeEqLocalRing
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators Matrix
open GlobalTheory
theorem _root_.solution {k : Type*} [Field k] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) k) :
    ∃ T : Matrix (Fin n) (Fin n) k, (A + T * (1 - B * A)).det ≠ 0  := by
  classical
  set C : Matrix (Fin n) (Fin n) k := 1 - B * A with hC
  set a := Matrix.toLin' A with ha
  set c := Matrix.toLin' C with hc
  set W := LinearMap.ker a with hW
  have cW : ∀ x ∈ W, c x = x := by
    intro x hx
    have : A.mulVec x = 0 := LinearMap.mem_ker.mp hx
    simp [hc, hC, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, this]
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.range a)
  have hdim : Module.finrank k W = Module.finrank k U := by
    have h1 := LinearMap.finrank_range_add_finrank_ker a
    have h2 := Submodule.finrank_add_eq_of_isCompl hU
    rw [← hW] at h1
    omega
  let f : W ≃ₗ[k] U := LinearEquiv.ofFinrankEq _ _ hdim
  obtain ⟨Z, hZ⟩ := Submodule.exists_isCompl W
  let g : (Fin n → k) →ₗ[k] (Fin n → k) := U.subtype ∘ₗ f.toLinearMap ∘ₗ Submodule.projectionOnto W Z hZ
  have gU : ∀ y, g y ∈ U := fun y => (f (Submodule.projectionOnto W Z hZ y)).2
  have hg : ∀ x (hx : x ∈ W), g x = (f ⟨x, hx⟩ : Fin n → k) := by
    intro x hx
    simp only [g, LinearMap.comp_apply]
    rw [show Submodule.projectionOnto W Z hZ x = ⟨x, hx⟩ from Submodule.projectionOnto_apply_left hZ ⟨x, hx⟩]
    rfl
  set T := LinearMap.toMatrix' g with hT
  refine ⟨T, ?_⟩
  have hinj : Function.Injective (Matrix.toLin' (A + T * C)) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have h0 : a x + g (c x) = 0 := by
      have : Matrix.toLin' (A + T * C) x = a x + g (c x) := by
        rw [map_add, Matrix.toLin'_mul, hT, Matrix.toLin'_toMatrix']
        rfl
      rw [← this]; exact hx
    have h1 : a x ∈ U := by
      have : a x = -g (c x) := eq_neg_of_add_eq_zero_left h0
      rw [this]; exact U.neg_mem (gU _)
    have h2 : a x = 0 := by
      have := Submodule.disjoint_def.mp hU.disjoint (a x) ⟨x, rfl⟩ h1
      exact this
    have h3 : x ∈ W := h2
    rw [h2, zero_add, cW x h3, hg x h3] at h0
    have : f ⟨x, h3⟩ = 0 := Subtype.ext h0
    have := (LinearEquiv.map_eq_zero_iff f).mp this
    simpa using congrArg Subtype.val this
  rw [← LinearMap.det_toLin']
  intro h
  have := LinearMap.bot_lt_ker_of_det_eq_zero h
  rw [LinearMap.ker_eq_bot.mpr hinj] at this
  exact lt_irrefl _ this
