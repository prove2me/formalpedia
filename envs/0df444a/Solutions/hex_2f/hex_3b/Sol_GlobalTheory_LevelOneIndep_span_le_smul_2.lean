-- Prove2me | solution 2 for GlobalTheory.LevelOneIndep.span_le_smul
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T16:25:36.74739+00:00
-- url     : https://prove2.me/submissions/ea1cfb18-6212-4a88-a5bc-a4ca9b3fa3a3

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
open MvPowerSeries
noncomputable section

theorem solution {O : Type} [CommRing O] (A : Type) [CommRing A] [Algebra O A] (I : Ideal O)
    (S : Set O) (hS : ∀ o ∈ S, o ∈ I) (x : A) (hx : x ∈ Ideal.span (algebraMap O A '' S)) :
    x ∈ I • (⊤ : Submodule O A) := by
  rw [Ideal.span] at hx
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun A).mp hx
  rw [← hc]
  apply Submodule.sum_mem
  intro i _
  have hi : i.val ∈ S := ht (Finset.mem_coe.mpr i.prop)
  have h1 : c i • algebraMap O A i.val = i.val • c i := by
    rw [smul_eq_mul, mul_comm, ← Algebra.smul_def]
  rw [h1]
  exact Submodule.smul_mem_smul (hS i.val hi) Submodule.mem_top