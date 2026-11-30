-- Prove2me | solution 1 for Nikodym.Scaffold.norm_emb_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T17:50:07.378136+00:00
-- url     : https://prove2.me/submissions/357725f5-afc1-49f9-a606-bf47e8faa8d1

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem solution {x : R} {T : ℝ} (hx : ∀ i, |σ i x| ≤ T) :
    ‖emb σ x‖ ≤ Real.sqrt (Fintype.card ι) * T := by
  by_cases hι : IsEmpty ι
  · have h0 : emb σ x = 0 := Subsingleton.elim _ _
    simp [h0]
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
  have hT : 0 ≤ T := (abs_nonneg _).trans (hx i₀)
  rw [EuclideanSpace.norm_eq]
  have : ∑ i, ‖(emb σ x) i‖ ^ 2 ≤ ∑ _i : ι, T ^ 2 := by
    apply Finset.sum_le_sum; intro i _
    have h := hx i
    simp only [emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (σ i x), sq_abs (σ i x)]
  calc Real.sqrt (∑ i, ‖(emb σ x) i‖ ^ 2) ≤ Real.sqrt (∑ _i : ι, T ^ 2) := Real.sqrt_le_sqrt this
    _ = Real.sqrt (Fintype.card ι) * T := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq hT]
