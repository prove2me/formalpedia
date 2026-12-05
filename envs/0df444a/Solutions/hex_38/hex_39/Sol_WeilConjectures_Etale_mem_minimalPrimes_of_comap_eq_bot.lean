-- Prove2me | solution 1 for WeilConjectures.Etale.mem_minimalPrimes_of_comap_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:14.974177+00:00
-- url     : https://prove2.me/submissions/f537495a-58e6-4a04-83e3-856748ac6a2b

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.mem_minimalPrimes_of_comap_eq_bot`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial

namespace WeilConjectures.Etale

/-- Primes over zero in an integral extension of a domain are minimal -/
theorem _root_.solution {E T : Type} [CommRing E] [IsDomain E] [CommRing T]
    [Algebra E T] [Algebra.IsIntegral E T] (P : Ideal T) [P.IsPrime]
    (hP : P.comap (algebraMap E T) = ⊥) : P ∈ minimalPrimes T := by
  refine ⟨⟨inferInstance, bot_le⟩, fun Q hQ hle ↦ ?_⟩
  haveI : Q.IsPrime := hQ.1
  by_contra hne
  have hlt : Q < P := lt_of_le_of_ne hle fun h ↦ hne (h ▸ le_refl _)
  have := Ideal.IsIntegral.comap_lt_comap (R := E) hlt
  rw [hP] at this
  exact (not_lt_bot this).elim

end WeilConjectures.Etale
end

end
