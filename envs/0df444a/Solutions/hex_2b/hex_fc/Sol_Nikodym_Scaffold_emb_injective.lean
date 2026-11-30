-- Prove2me | solution 1 for Nikodym.Scaffold.emb_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:39:10.646001+00:00
-- url     : https://prove2.me/submissions/fd629361-db2e-44a4-b044-3d390c9b88d5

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
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (h : Scaffold b σ φ K₀ K₁) : Function.Injective (emb σ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hσ : ∀ i, |σ i x| ≤ 0 := fun i ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hx
    simp only [emb_apply, PiLp.zero_apply] at this
    simp [this]
  rw [b.ext_elem_iff]
  intro k
  have hk := h.coord_bound x 0 hσ k
  rw [mul_zero] at hk
  have : (b.repr x k : ℝ) = 0 := abs_nonpos_iff.mp hk
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact_mod_cast this
end Nikodym.Scaffold
