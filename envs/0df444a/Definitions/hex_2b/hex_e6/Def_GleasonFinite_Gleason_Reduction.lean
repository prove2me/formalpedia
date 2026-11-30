-- Prove2me | Definitions.hex_2b.hex_e6.Def_GleasonFinite_Gleason_Reduction
-- name    : GleasonFinite_Gleason_Reduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:58:27.363727+00:00
-- url     : https://prove2.me/theorems/2be6fab5-42a4-4da3-9890-404d16786398
-- title:
--   Reduction
-- statement:
--   Definitions and structural lemmas for Reduction, from Zayn Blore (zblore/gleason-finite-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Gleason's theorem in finite-dimensional complex Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Reduction.lean

module
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
set_option autoImplicit false
@[expose] public section
@[expose] public section
open Matrix
open scoped ComplexOrder
namespace Gleason
def CoreLemma : Prop :=
  ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (W : ℝ), IsFrameFunction ℝ f W →
    (∀ x, ‖x‖ = 1 → 0 ≤ f x) →
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm ∧ ∀ x, ‖x‖ = 1 → f x = ⇑x ⬝ᵥ (A *ᵥ ⇑x)
variable {N : ℕ}
end Gleason
end


