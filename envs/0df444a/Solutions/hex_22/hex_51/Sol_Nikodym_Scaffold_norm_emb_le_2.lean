-- Prove2me | solution 2 for Nikodym.Scaffold.norm_emb_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:18:11.510688+00:00
-- url     : https://prove2.me/submissions/4d5c1658-5a50-4dc2-869a-7583068f97fc

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.emb_apply
attribute [local simp] Nikodym.Scaffold.neg_mem_box_iff

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution {x : R} {T : ℝ} (hx : ∀ i, |σ i x| ≤ T) :
    ‖emb σ x‖ ≤ Real.sqrt (Fintype.card ι) * T := by
  have hsq : ‖emb σ x‖ ^ 2 ≤ Fintype.card ι * T ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, (emb σ x i) ^ 2 ≤ ∑ _i : ι, T ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [emb_apply, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = Fintype.card ι * T ^ 2 := by simp
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : emb σ x = 0 := by ext i; exact hι.elim i
    simp [this]
  · have hT : 0 ≤ T := (abs_nonneg _).trans (hx (Classical.arbitrary ι))
    have : ‖emb σ x‖ ≤ Real.sqrt (Fintype.card ι * T ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hT] at this
end Nikodym.Scaffold
