-- Prove2me | solution 1 for P2M_Nikodym_Scaffold_mono_K__7f93c9d46abb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:31:30.569942+00:00
-- url     : https://prove2.me/submissions/a8e8fe38-66a3-4b9a-9b60-f5a7f99286cc

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold

set_option autoImplicit true
open Nikodym
open Finset
namespace Nikodym
namespace Scaffold
theorem _root_.solution {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F]
    [Fintype F] {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ K₀' : ℝ}
    (h : Scaffold b σ φ K₀ K₁) (hle : K₀ ≤ K₀') : Scaffold b σ φ K₀' K₁ where
  card_eq := h.card_eq
  basis_bound := fun i k ↦ (h.basis_bound i k).trans hle
  coord_bound := h.coord_bound
  trace_int := h.trace_int
  small_ker := h.small_ker
end Scaffold
end Nikodym
