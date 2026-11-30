-- Prove2me | solution 1 for Nikodym.Scaffold.exists_energy_fiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:45:27.347225+00:00
-- url     : https://prove2.me/submissions/7a5e6153-e386-4f01-bfb9-d75b0eb8ad70

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_2d.hex_03.Thm_Nikodym_Scaffold_color_mem_colorBox
import Theorems.hex_be.hex_fb.Thm_Nikodym_Scaffold_zero_mem_colorBox
import Theorems.hex_7e.hex_4e.Thm_Nikodym_Scaffold_card_colorBox_le

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
variable (n q k)
variable {n q k}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    (hρ2 : Fintype.card ι * ρ ^ 2 * (k + 1) ^ 2 ≤ 1) :
    ∃ B : Finset (Fin k → R), B ⊆ digitSpace S n q k ρ ∧
      (∀ w ∈ B, ∀ w' ∈ B, color σ n q k w = color σ n q k w') ∧
      ((digitSpace S n q k ρ).card : ℝ) /
        (2 ^ k * ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2) ≤ B.card := by
  classical
  set W := digitSpace S n q k ρ with hW
  set t := colorBox n q k with ht
  have ht_ne : t.Nonempty := ⟨0, zero_mem_colorBox⟩
  have ht_pos : (0 : ℝ) < t.card := by exact_mod_cast Finset.card_pos.mpr ht_ne
  have hmaps : ∀ w ∈ W, color σ n q k w ∈ t := fun w hw ↦
    color_mem_colorBox S hq hρ hρ2 hw
  obtain ⟨c, -, hc⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b := (W.card : ℝ) / t.card) hmaps ht_ne
    (by rw [nsmul_eq_mul, mul_div_cancel₀ _ ht_pos.ne'])
  refine ⟨W.filter (fun w ↦ color σ n q k w = c), Finset.filter_subset _ _, ?_, ?_⟩
  · intro w hw w' hw'
    rw [Finset.mem_filter] at hw hw'
    rw [hw.2, hw'.2]
  · refine le_trans ?_ hc
    have hcard : (t.card : ℝ) ≤ 2 ^ k * ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2 := by
      have := card_colorBox_le (n := n) (k := k) hq
      rw [← ht] at this
      exact_mod_cast this
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht_pos hcard
end Nikodym.Scaffold
