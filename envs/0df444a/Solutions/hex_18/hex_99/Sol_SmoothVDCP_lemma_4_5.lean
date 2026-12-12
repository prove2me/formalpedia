-- Prove2me | solution 1 for SmoothVDCP.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @agupte
-- created : 2026-12-12T07:14:04.697396+00:00
-- url     : https://prove2.me/submissions/a5f97be9-d50d-4e47-8027-2e4a58c8f2c2

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

open SmoothVDCP

open Classical in
theorem solution (p : ℕ) [Fact p.Prime] (H : Type*) [AddCommGroup H] [Fintype H]
    (ℓ : ℕ) (s : H) (f : Fin ℓ → ZMod p → AddChar H ℂ) (u : Fin ℓ → ZMod p) (hu : u ≠ 0)
    (z : Fin ℓ → ZMod p) :
    let Φ : (Fin ℓ → ZMod p) → ℂ := fun x => (1 / Real.sqrt p : ℂ) ^ ℓ * ∏ i, f i (x i) s
    (∑ y : Fin ℓ → ZMod p, if (∃ t : ZMod p, y = z + t • u) then ‖Φ y‖ ^ 2 else 0) =
        (p : ℝ) ^ (1 - (ℓ : ℤ)) ∧
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ t : ZMod p,
        Φ (z + t • u) = (Real.sqrt ((p : ℝ) ^ (1 - (ℓ : ℤ))) : ℂ) * γ *
          fourierAmp (combine f u z).1 s t := by
  intro Φ
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsq : (0:ℝ) < Real.sqrt p := Real.sqrt_pos.2 hp
  have hnorm : ∀ y, ‖Φ y‖ ^ 2 = (p:ℝ) ^ (-(ℓ:ℤ)) := by
    intro y
    simp only [Φ, norm_mul, norm_pow, norm_prod, AddChar.norm_apply, Finset.prod_const_one,
      mul_one, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hsq.le]
    rw [← pow_mul, mul_comm, pow_mul, div_pow, Real.sq_sqrt hp.le, one_pow, zpow_neg,
      zpow_natCast, one_div, inv_pow]
  have hinj : Function.Injective (fun t : ZMod p => z + t • u) :=
    fun a b h => smul_left_injective (ZMod p) hu (add_left_cancel h)
  have hfilter : (Finset.univ.filter (fun y => ∃ t : ZMod p, y = z + t • u)) =
      Finset.univ.image (fun t : ZMod p => z + t • u) := by
    ext y; simp [eq_comm]
  refine ⟨?_, ∏ i, f i (z i) s, ?_, ?_⟩
  · rw [← Finset.sum_filter, Finset.sum_congr rfl (fun y _ => hnorm y), Finset.sum_const, hfilter,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      show (1 - (ℓ:ℤ)) = 1 + (-(ℓ:ℤ)) by ring, zpow_add₀ hp.ne', zpow_one]
  · simp [norm_prod, AddChar.norm_apply]
  · intro t
    have hc : Real.sqrt ((p:ℝ) ^ (1 - (ℓ:ℤ))) * (1 / Real.sqrt p) = (1 / Real.sqrt p) ^ ℓ := by
      have h1 : (p:ℝ) ^ (1 - (ℓ:ℤ)) = (Real.sqrt p ^ (1 - (ℓ:ℤ))) ^ 2 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, Real.sq_sqrt hp.le]
      rw [h1, Real.sqrt_sq (zpow_nonneg hsq.le _), zpow_sub₀ hsq.ne', zpow_one, zpow_natCast]
      field_simp
      rw [← mul_pow, mul_one_div_cancel hsq.ne', one_pow]
    have h2 : (Real.sqrt ((p:ℝ) ^ (1 - (ℓ:ℤ))) : ℂ) * (1 / Real.sqrt p : ℂ) =
        (1 / Real.sqrt p : ℂ) ^ ℓ := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hc
      push_cast at this
      exact this
    have hne : ∀ i, f i (z i) s ≠ 0 := by
      intro i h
      have := AddChar.norm_apply (f i (z i)) s
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have h1 : (∏ i, f i (z i) s) * ((combine f u z).1 t) s = ∏ i, f i (z i + t * u i) s := by
      simp only [combine, AddChar.sum_apply, AddChar.sub_apply']
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => mul_div_cancel₀ _ (hne i))
    simp only [Φ, fourierAmp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-((Real.sqrt ((p:ℝ) ^ (1 - (ℓ:ℤ))) : ℂ) * (1 / Real.sqrt p : ℂ))) * h1 -
      (∏ i, f i (z i + t * u i) s) * h2
