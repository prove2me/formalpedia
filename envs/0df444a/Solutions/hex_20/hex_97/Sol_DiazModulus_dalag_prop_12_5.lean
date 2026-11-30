-- Prove2me | solution 1 for DiazModulus.dalag_prop_12_5
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-11-29T15:21:38.581134+00:00
-- url     : https://prove2.me/submissions/4fe34abe-7cae-4955-9ce3-3d0998b0dfc0

import Mathlib
import Definitions.hex_38.hex_06.Def_DiazModulus
import Theorems.hex_5f.hex_c2.Thm_DiazModulus_dalag_prop_12_5_card

open Complex ComplexConjugate

/-! # DALAG Proposition 12.5

Let `T` be a space of linear maps `U → V` over an infinite field `k`, `U` finite-dimensional, let `θ ∈ T` have the
largest rank in `T`, and let `ξ ∈ T`. Then `ξ` maps the kernel of `θ` into the image of `θ`.

This is the case of the form of the proposition that asks only for more than `rank θ` elements in `k`: the rank of
`θ` is a natural number, and an infinite field has more elements than any natural number. -/

namespace RC11_P12_5
open DiazModulus

/-- An infinite type has more elements than any natural number. -/
theorem natCast_lt_mk (k : Type*) [Infinite k] (n : ℕ) : (n : Cardinal) < Cardinal.mk k :=
  Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk k)

end RC11_P12_5

open DiazModulus RC11_P12_5 in
theorem solution {k U V : Type*} [Field k] [Infinite k] [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] [AddCommGroup V] [Module k V] (T : Submodule k (U →ₗ[k] V))
    (θ : U →ₗ[k] V) (hθ : θ ∈ T)
    (hmax : ∀ φ ∈ T, Module.finrank k (LinearMap.range φ) ≤ Module.finrank k (LinearMap.range θ))
    (ξ : U →ₗ[k] V) (hξ : ξ ∈ T) :
    (LinearMap.ker θ).map ξ ≤ LinearMap.range θ := by
  exact DiazModulus.dalag_prop_12_5_card T θ hθ hmax (RC11_P12_5.natCast_lt_mk k _) ξ hξ
