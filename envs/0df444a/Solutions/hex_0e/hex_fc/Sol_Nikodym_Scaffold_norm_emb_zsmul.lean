-- Prove2me | solution 1 for Nikodym.Scaffold.norm_emb_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:33:57.644458+00:00
-- url     : https://prove2.me/submissions/8b8006a8-8ba8-4ed1-8738-d6ae0e8092da

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution (z : ℤ) (x : R) : ‖emb σ (z • x)‖ = |z| * ‖emb σ x‖ := by
  rw [map_zsmul, norm_zsmul ℝ, Real.norm_eq_abs, Int.cast_abs]
end Nikodym.Scaffold
