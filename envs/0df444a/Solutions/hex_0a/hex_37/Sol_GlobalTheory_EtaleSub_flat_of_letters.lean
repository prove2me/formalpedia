-- Prove2me | solution 1 for GlobalTheory.EtaleSub.flat_of_letters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:29:51.638752+00:00
-- url     : https://prove2.me/submissions/db8cc9a9-ebad-44ab-9c7a-7c53e1a6e2df

import Mathlib
import Definitions.hex_9a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubOfMemSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.EtaleSub
namespace GlobalTheory.EtaleSub
theorem _root_.solution {E M ι : Type} [CommRing E] [AddCommGroup M] [Module E M] [Fintype ι]
    (e : ι → E) (he : ∑ i, e i = 1) (hid : ∀ i, e i * e i = e i) (ϖ : E)
    (hS : ∀ i x, e i * x = 0 ∨ ∃ (k : ℕ) (u : E), IsUnit u ∧ e i * x = e i * ϖ ^ k * u)
    (hM : ∀ m : M, ϖ • m = 0 → m = 0) : Module.Flat E M := by
  classical
  have hMk : ∀ (k : ℕ) (m : M), ϖ ^ k • m = 0 → m = 0 := by
    intro k
    induction k with
    | zero => intro m h; simpa using h
    | succ k ih => intro m h; rw [pow_succ, mul_smul] at h; exact hM _ (ih _ h)
  rw [Module.Flat.iff_lift_lsmul_comp_subtype_injective]
  intro I _
  rw [injective_iff_map_eq_zero]
  intro t ht
  have key : ∀ i, e i • t = 0 := by
    intro i
    by_cases h : ∃ k : ℕ, e i * ϖ ^ k ∈ I
    · let d : I := ⟨e i * ϖ ^ Nat.find h, Nat.find_spec h⟩
      have h1 : ∀ s : I ⊗[E] M, ∃ m : M, e i • s = d ⊗ₜ m := by
        intro s
        induction s using TensorProduct.induction_on with
        | zero => exact ⟨0, by simp⟩
        | tmul a m =>
          rw [TensorProduct.smul_tmul']
          rcases hS i a with h0 | ⟨k, u, hu, hk⟩
          · have : e i • a = 0 := Subtype.ext h0
            exact ⟨0, by rw [this]; simp⟩
          · have hk' : e i * ϖ ^ k ∈ I := by
              rw [← Ideal.mul_unit_mem_iff_mem I hu, ← hk]
              exact I.mul_mem_left _ a.2
            obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.find_min' h hk')
            have : e i • a = (ϖ ^ j * u) • d := Subtype.ext (by
              change e i * a = ϖ ^ j * u * (e i * ϖ ^ Nat.find h)
              rw [hk]; ring)
            exact ⟨(ϖ ^ j * u) • m, by rw [this, TensorProduct.smul_tmul]⟩
        | add x y hx hy =>
          obtain ⟨m, hm⟩ := hx
          obtain ⟨m', hm'⟩ := hy
          exact ⟨m + m', by rw [smul_add, hm, hm', TensorProduct.tmul_add]⟩
      obtain ⟨m, hm⟩ := h1 t
      have h2 : (d : E) • m = 0 := by
        have := congrArg (TensorProduct.lift ((LinearMap.lsmul E M).comp I.subtype)) hm
        rw [map_smul, ht, smul_zero] at this
        simpa using this.symm
      have h3 : e i • m = 0 := hMk (Nat.find h) _ (by rw [← mul_smul, mul_comm]; exact h2)
      have h4 : d = e i • d := Subtype.ext (by
        change e i * ϖ ^ Nat.find h = e i * (e i * ϖ ^ Nat.find h)
        rw [← mul_assoc, hid])
      rw [hm, h4, TensorProduct.smul_tmul, h3, TensorProduct.tmul_zero]
    · clear ht
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a m =>
        rw [TensorProduct.smul_tmul']
        rcases hS i a with h0 | ⟨k, u, hu, hk⟩
        · have : e i • a = 0 := Subtype.ext h0
          rw [this]; simp
        · refine absurd ⟨k, ?_⟩ h
          rw [← Ideal.mul_unit_mem_iff_mem I hu, ← hk]
          exact I.mul_mem_left _ a.2
      | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  rw [← one_smul E t, ← he, Finset.sum_smul]
  exact Finset.sum_eq_zero fun i _ => key i
end GlobalTheory.EtaleSub
