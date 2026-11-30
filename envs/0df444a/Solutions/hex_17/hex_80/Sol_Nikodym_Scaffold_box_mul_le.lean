-- Prove2me | solution 1 for Nikodym.Scaffold.box_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:30:35.586478+00:00
-- url     : https://prove2.me/submissions/831048eb-7ecd-4c0a-93c0-43a7d6da20cd

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution {x y : R} {S T : ℝ} (hx : ∀ i, |σ i x| ≤ S) (hy : ∀ i, |σ i y| ≤ T) :
    ∀ i, |σ i (x * y)| ≤ S * T :=
  fun i ↦ by
    rw [map_mul, abs_mul]
    exact mul_le_mul (hx i) (hy i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))
end Nikodym.Scaffold
