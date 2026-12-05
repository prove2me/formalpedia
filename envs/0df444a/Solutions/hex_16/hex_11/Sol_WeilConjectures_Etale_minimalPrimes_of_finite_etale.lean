-- Prove2me | solution 1 for WeilConjectures.Etale.minimalPrimes_of_finite_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:14.385475+00:00
-- url     : https://prove2.me/submissions/6253f486-c391-43c4-88e8-d8151a0ca019

import Mathlib
import Theorems.hex_3c.hex_7f.Thm_WeilConjectures_Etale_minimalPrime_eq_ker_of_isDomain_localization
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.minimalPrimes_of_finite_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace WeilConjectures.Etale

/-- Minimal primes of a finite étale algebra over a normal domain -/
theorem _root_.solution (S D : Type) [CommRing S] [IsDomain S]
    [IsIntegrallyClosed S] [IsNoetherianRing S] [CommRing D] [Algebra S D] [Module.Finite S D]
    [Algebra.Etale S D] :
    (minimalPrimes D).Finite ∧ IsReduced D ∧
      (∀ q ∈ minimalPrimes D, ∀ q' ∈ minimalPrimes D, q ≠ q' → q ⊔ q' = ⊤) ∧
      ∀ q ∈ minimalPrimes D, ∃ e : D, IsIdempotentElem e ∧ q = Ideal.span {1 - e} := by
  classical
  haveI : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing S D
  have hdom : ∀ (m : Ideal D) [m.IsPrime], IsDomain (Localization.AtPrime m) := fun m _ ↦
    (Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime S D m
      (Localization.AtPrime m)).1
  have hfin : (minimalPrimes D).Finite := minimalPrimes.finite_of_isNoetherianRing D
  have hred : IsReduced D := by
    refine isReduced_ofLocalizationMaximal D fun m hm ↦ ?_
    haveI := hdom m
    infer_instance
  have hcop : ∀ q ∈ minimalPrimes D, ∀ q' ∈ minimalPrimes D, q ≠ q' → q ⊔ q' = ⊤ := by
    intro q hq q' hq' hne
    by_contra htop
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
    haveI := hm.isPrime
    haveI := hdom m
    exact hne ((minimalPrime_eq_ker_of_isDomain_localization m q hq (le_sup_left.trans hle)).trans
      (minimalPrime_eq_ker_of_isDomain_localization m q' hq' (le_sup_right.trans hle)).symm)
  refine ⟨hfin, hred, hcop, fun q hq ↦ ?_⟩
  let s : Finset (Ideal D) := hfin.toFinset.erase q
  have hco : IsCoprime q (⨅ j ∈ s, j) := by
    refine Ideal.isCoprime_biInf fun j hj ↦ ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    have hj' := Finset.mem_erase.mp hj
    exact hcop q hq j (hfin.mem_toFinset.mp hj'.2) (Ne.symm hj'.1)
  rw [Ideal.isCoprime_iff_exists] at hco
  obtain ⟨a, ha, b, hb, hab⟩ := hco
  have hinf : q ⊓ (⨅ j ∈ s, j) = ⊥ := by
    have h1 : q ⊓ (⨅ j ∈ s, j) ≤ sInf (minimalPrimes D) := by
      refine le_sInf fun j hj ↦ ?_
      by_cases hjq : j = q
      · subst hjq
        exact inf_le_left
      · exact inf_le_right.trans (iInf₂_le j (Finset.mem_erase.mpr ⟨hjq,
          hfin.mem_toFinset.mpr hj⟩))
    have h2 : sInf (minimalPrimes D) = ⊥ := by
      rw [minimalPrimes, Ideal.sInf_minimalPrimes]
      exact nilradical_eq_zero D
    exact le_bot_iff.mp (h1.trans h2.le)
  have hmul : ∀ x ∈ q, x * b = 0 := fun x hx ↦ by
    have : x * b ∈ q ⊓ (⨅ j ∈ s, j) := ⟨q.mul_mem_right b hx, Ideal.mul_mem_left _ x hb⟩
    rwa [hinf, Ideal.mem_bot] at this
  refine ⟨b, ?_, ?_⟩
  · have h := hmul a ha
    change b * b = b
    have : b * b = b - a * b := by linear_combination b * hab
    rw [this, h, sub_zero]
  · have h1e : 1 - b = a := by rw [← hab]; ring
    rw [h1e]
    refine le_antisymm (fun x hx ↦ ?_) ((Ideal.span_singleton_le_iff_mem q).mpr ha)
    rw [Ideal.mem_span_singleton]
    refine ⟨x, ?_⟩
    calc x = x * a + x * b := by rw [← mul_add, hab, mul_one]
      _ = a * x := by rw [hmul x hx, add_zero, mul_comm]

end WeilConjectures.Etale
end

end
