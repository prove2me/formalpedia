-- Prove2me | solution 1 for WeilConjectures.P1Proper.flat_away_of_forall_flat_localization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:47:57.008149+00:00
-- url     : https://prove2.me/submissions/acc805a7-4fc4-49b4-bb46-7e1c492be073

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.flat_away_of_forall_flat_localization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false

universe u

section Flat

variable {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]

/-- Flatness of a localization at an element from flatness at the primes it avoids -/
theorem _root_.solution (s : C)
    (H : ∀ Q : PrimeSpectrum C, s ∉ Q.asIdeal → Module.Flat B (Localization.AtPrime Q.asIdeal)) :
    Module.Flat B (Localization.Away s) := by
  refine Module.flat_of_isLocalized_maximal (Localization.Away s) (Localization.Away s)
    (fun P _ => Localization.AtPrime P) (fun P _ => Algebra.linearMap _ _) ?_
  intro P _
  set Q := P.comap (algebraMap C (Localization.Away s))
  have hQ : s ∉ Q := by
    intro hs
    have hu : IsUnit (algebraMap C (Localization.Away s) s) := IsLocalization.Away.algebraMap_isUnit s
    exact (Ideal.IsMaximal.ne_top (I := P) ‹_›) (Ideal.eq_top_of_isUnit_mem P hs hu)
  have := H ⟨Q, inferInstance⟩ hQ
  exact Module.Flat.of_linearEquiv
    ((IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers s)
      P).symm.toLinearEquiv.restrictScalars B)

end Flat

end WeilConjectures.P1Proper
end

end
