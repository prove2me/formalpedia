-- Prove2me | solution 1 for WeilConjectures.Etale.exists_tHens_equiv_of_le_radical
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:03.806828+00:00
-- url     : https://prove2.me/submissions/221f1037-29b0-4914-97af-71a5f1fb0921

import Mathlib
import Theorems.hex_3b.hex_39.Thm_WeilConjectures_Etale_isMaximal_tIdeal_maximalIdeal
import Theorems.hex_d5.hex_98.Thm_WeilConjectures_Etale_nonempty_algEquiv_pairHenselization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_tHens_equiv_of_le_radical`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open Polynomial IsLocalRing WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.Etale.Henselization

namespace WeilConjectures.Etale

universe u

/-- Henselization along an ideal of definition -/
theorem _root_.solution (S : Type) [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] (I : Ideal S) (hI : I ≤ maximalIdeal S)
    (hrad : maximalIdeal S ≤ I.radical) :
    ∃ e : THens S I ≃+* THens S (maximalIdeal S),
      ∀ s, e (tBase S I s) = tBase S (maximalIdeal S) s := by
  have : (tIdeal S (maximalIdeal S)).IsMaximal := isMaximal_tIdeal_maximalIdeal S
  have h12 : tIdeal S I ≤ tIdeal S (maximalIdeal S) := sup_le_sup_right (Ideal.map_mono hI) _
  have hrad' : tIdeal S (maximalIdeal S) ≤ (tIdeal S I).radical := by
    refine sup_le ?_ ((Ideal.span_le.2 ?_).trans Ideal.le_radical)
    · rw [Ideal.map_le_iff_le_comap]
      intro m hm
      obtain ⟨n, hn⟩ := hrad hm
      exact ⟨n, by rw [← map_pow]; exact Ideal.mem_sup_left (Ideal.mem_map_of_mem C hn)⟩
    · rw [Set.singleton_subset_iff]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self X)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad'
    (IsNoetherian.noetherian (tIdeal S (maximalIdeal S)))
  obtain ⟨e⟩ := nonempty_algEquiv_pairHenselization (tIdeal S I) (tIdeal S (maximalIdeal S)) h12 k hk
  exact ⟨e.toRingEquiv, fun s ↦ e.commutes (C s)⟩

end WeilConjectures.Etale
end

end
