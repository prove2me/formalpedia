-- Prove2me | solution 1 for WeilConjectures.Etale.normal_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:22.263352+00:00
-- url     : https://prove2.me/submissions/af051e8e-c665-4e49-bd6b-5ebd64e87e6e

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.normal_of_ringEquiv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- Normality of local rings is invariant under isomorphism -/
theorem _root_.solution {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (hA : ∀ (Q : Ideal A) [Q.IsPrime],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (Q : Ideal B) [Q.IsPrime] :
    IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) := by
  let Q' : Ideal A := Q.comap e.toRingHom
  haveI : Q'.IsPrime := Ideal.comap_isPrime _ _
  have H : Q'.primeCompl.map e.toMonoidHom = Q.primeCompl := by
    ext y
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Q', Ideal.mem_comap]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨e.symm y, by simpa using hy, by simp⟩
  let φ : Localization.AtPrime Q' ≃+* Localization.AtPrime Q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q') (Localization.AtPrime Q) e H
  obtain ⟨hd, hic⟩ := hA Q'
  exact ⟨Function.Injective.isDomain (φ.symm.toRingHom) (by exact φ.symm.injective),
    IsIntegrallyClosed.of_equiv φ⟩

end WeilConjectures.Etale

end
