-- Prove2me | solution 1 for Nikodym.Scaffold.card_digitSpace_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:45:38.601134+00:00
-- url     : https://prove2.me/submissions/652970ed-5440-4e8c-93a2-786afa58feda

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
import Theorems.hex_45.hex_62.Thm_Nikodym_Scaffold_prod_Ico_one_eq_prod_fin
import Theorems.hex_53.hex_10.Thm_Nikodym_Params_prod_Q_pow_ge
import Theorems.hex_d2.hex_43.Thm_Nikodym_Scaffold_card_digitSpace
import Theorems.hex_67.hex_3a.Thm_Nikodym_Scaffold_le_card_boxFinset
import Theorems.hex_88.hex_a6.Thm_Nikodym_Scaffold_radix_apply
attribute [local simp] Nikodym.Scaffold.radix_apply



set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀) (hcard : Fintype.card ι = n)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hq : 2 ^ (n * 2 ^ k) ≤ q) (hρ : 0 ≤ ρ) :
    (ρ / (2 * n * K₀)) ^ (n * k) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k) ≤
      ((digitSpace S n q k ρ).card : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  -- S03 for each factor
  have hbox : ∀ i : Fin k,
      (ρ * radix n q k i / (n * K₀)) ^ n ≤ ((S.boxFinset (ρ * radix n q k i)).card : ℝ) := by
    intro i
    have := S.le_card_boxFinset hK₀ (T := ρ * radix n q k i) (by positivity)
    rwa [hcard] at this
  -- Q02 for the product of the radices
  have hprodQ : 2 ^ (-(n : ℝ) * k) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k) ≤
      ∏ i : Fin k, (Params.Q n q (i.val + 1) : ℝ) ^ n := by
    have h := Params.prod_Q_pow_ge (n := n) (q := q) (h := k + 1) hn (by omega) hq
    rw [Nat.add_sub_cancel, prod_Ico_one_eq_prod_fin (fun i ↦ (Params.Q n q i : ℝ) ^ n)] at h
    have hcast : (((k + 1 : ℕ) : ℝ) - 1) = k := by push_cast; ring
    rw [hcast] at h
    exact h
  have h2 : (2 : ℝ) ^ (-(n : ℝ) * k) = ((2 : ℝ) ^ (n * k))⁻¹ := by
    rw [neg_mul, rpow_neg zero_le_two, ← Nat.cast_mul, rpow_natCast]
  calc (ρ / (2 * n * K₀)) ^ (n * k) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k)
      = (ρ / (n * K₀)) ^ (n * k) * (2 ^ (-(n : ℝ) * k) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k)) := by
        rw [h2, show ρ / (2 * n * K₀) = ρ / (n * K₀) / 2 by ring, div_pow]
        ring
    _ ≤ (ρ / (n * K₀)) ^ (n * k) * ∏ i : Fin k, (Params.Q n q (i.val + 1) : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hprodQ (by positivity)
    _ = ∏ i : Fin k, (ρ * radix n q k i / (n * K₀)) ^ n := by
        simp_rw [radix_apply, mul_div_right_comm, mul_pow, prod_mul_distrib, prod_const,
          card_univ, Fintype.card_fin, ← pow_mul]
    _ ≤ ∏ i : Fin k, ((S.boxFinset (ρ * radix n q k i)).card : ℝ) :=
        prod_le_prod (fun i _ ↦ by positivity) (fun i _ ↦ hbox i)
    _ = ((digitSpace S n q k ρ).card : ℝ) := by rw [card_digitSpace, Nat.cast_prod]
end Nikodym.Scaffold
