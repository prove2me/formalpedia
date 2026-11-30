-- Prove2me | solution 1 for Nikodym.Scaffold.one_le_norm_emb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:54:06.14856+00:00
-- url     : https://prove2.me/submissions/b17c2856-4cdd-438d-908e-d72b7c055698

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Theorems.hex_75.hex_ff.Thm_Nikodym_Scaffold_norm_emb_sq
import Theorems.hex_b6.hex_7b.Thm_Nikodym_Scaffold_emb_ne_zero

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (h : Scaffold b σ φ K₀ K₁) {x : R} (hx : x ≠ 0) : 1 ≤ ‖emb σ x‖ := by
  obtain ⟨z, hz⟩ := h.trace_int (x ^ 2)
  have hz' : ‖emb σ x‖ ^ 2 = z := by rw [norm_emb_sq]; exact hz
  have hpos : 0 < ‖emb σ x‖ ^ 2 := by
    have := norm_pos_iff.mpr (h.emb_ne_zero hx)
    positivity
  have hz1 : (1 : ℝ) ≤ z := by
    rw [hz'] at hpos
    exact_mod_cast (Int.cast_pos.mp hpos : 0 < z)
  rw [← one_le_sq_iff₀ (norm_nonneg _), hz']
  exact hz1
end Nikodym.Scaffold
