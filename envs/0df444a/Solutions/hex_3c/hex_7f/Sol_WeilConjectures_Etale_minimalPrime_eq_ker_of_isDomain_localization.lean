-- Prove2me | solution 1 for WeilConjectures.Etale.minimalPrime_eq_ker_of_isDomain_localization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:18.879398+00:00
-- url     : https://prove2.me/submissions/a69dd821-4781-4b34-9924-2e9727cf255a

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.minimalPrime_eq_ker_of_isDomain_localization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace WeilConjectures.Etale

/-- A minimal prime below a prime with domain localization is the kernel -/
theorem _root_.solution {D : Type} [CommRing D] (m : Ideal D)
    [m.IsPrime] [IsDomain (Localization.AtPrime m)] (q : Ideal D) (hq : q ∈ minimalPrimes D)
    (hqm : q ≤ m) : q = RingHom.ker (algebraMap D (Localization.AtPrime m)) := by
  have hker_le : RingHom.ker (algebraMap D (Localization.AtPrime m)) ≤ q := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl (Localization.AtPrime m) x).mp hx
    have hs' : (s : D) ∉ q := fun h ↦ s.2 (hqm h)
    exact ((hq.1.1.mem_or_mem (hs ▸ q.zero_mem)).resolve_left hs')
  haveI : (RingHom.ker (algebraMap D (Localization.AtPrime m))).IsPrime := RingHom.ker_isPrime _
  exact le_antisymm (hq.2 ⟨inferInstance, bot_le⟩ hker_le) hker_le

end WeilConjectures.Etale
end

end
