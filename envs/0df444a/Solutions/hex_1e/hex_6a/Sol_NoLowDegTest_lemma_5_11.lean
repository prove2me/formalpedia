-- Prove2me | solution 1 for NoLowDegTest.lemma_5_11
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:30:48.288047+00:00
-- url     : https://prove2.me/submissions/9aca60ef-f3e0-483c-810d-b64c0d85245a

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

theorem solution {m q : ℕ} [Fact q.Prime] (d : ℕ) (e e' : (Fin m → ZMod q) → ZMod q) :
    EMat m q d *ᵥ e = EMat m q d *ᵥ e' ↔ simD m q d e e' := by
  constructor
  · intro h f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, rfl⟩ := hx
      have := congrFun h α
      simp only [mulVec, dotProduct, EMat] at this
      simpa [mul_comm] using this
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy]
    | smul c x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ i, e i * (c * x i) = c * ∑ i, e i * x i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
        _ = c * ∑ i, e' i * x i := by rw [hx]
        _ = ∑ i, e' i * (c * x i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  · intro h
    funext α
    have := h (monomial α.1) (Submodule.subset_span ⟨α, rfl⟩)
    simp only [mulVec, dotProduct, EMat]
    simpa [mul_comm] using this

