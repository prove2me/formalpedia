-- Prove2me | solution 1 for WeilConjectures.Etale.mem_radField_iff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:05.806148+00:00
-- url     : https://prove2.me/submissions/8dd597ff-1ea3-403e-be22-0b4f303839d6

import Mathlib
import Definitions.hex_6b.hex_10.Def_WeilConjectures_Etale_FinPointRad

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.mem_radField_iff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct Polynomial

namespace WeilConjectures.Etale

universe u v

section RadField

variable {R : Type*} [CommRing R] {Ω : Type v} [Field Ω]

/-- Characterization of the radicial closure of the image of a ring map -/
theorem _root_.solution (φ : R →+* Ω) (x : Ω) :
    x ∈ radField φ ↔ ∃ n : ℕ, x ^ (ringExpChar Ω) ^ n ∈ Subfield.closure (Set.range φ) := by
  set K := Subfield.closure (Set.range φ)
  have : ExpChar Ω (ringExpChar K) :=
    expChar_of_injective_algebraMap (algebraMap K Ω).injective _
  have hq : ringExpChar Ω = ringExpChar K := ringExpChar.eq Ω _
  change x ∈ perfectClosure K Ω ↔ _
  rw [mem_perfectClosure_iff, hq]
  constructor
  · rintro ⟨n, y, hy⟩
    exact ⟨n, hy ▸ y.2⟩
  · rintro ⟨n, h⟩
    exact ⟨n, ⟨_, h⟩, rfl⟩

end RadField

end WeilConjectures.Etale

end
