-- Prove2me | solution 1 for WeilConjectures.Etale.exists_eq_of_isIntegral_localization_of_normal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:09.38081+00:00
-- url     : https://prove2.me/submissions/ba94ffa6-3029-4517-ba6b-496a11a1bfaa

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_eq_of_isIntegral_localization_of_normal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace WeilConjectures.Etale

/-- A ring with normal local rings is integrally closed in its localizations at nonzerodivisors -/
theorem _root_.solution {T Ty : Type} [CommRing T] [CommRing Ty]
    [Algebra T Ty] (S : Submonoid T) [IsLocalization S Ty] (hS : S ≤ nonZeroDivisors T)
    (hnorm : ∀ (P : Ideal T) [P.IsMaximal],
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P))
    (x : Ty) (hx : IsIntegral T x) : ∃ t : T, algebraMap T Ty t = x := by
  classical
  let N : Submodule T Ty := LinearMap.range (Algebra.linearMap T Ty)
  let I : Ideal T := N.comap (LinearMap.toSpanSingleton T Ty x)
  suffices hI : I = ⊤ by
    have h1 : (1 : T) ∈ I := hI ▸ Submodule.mem_top
    obtain ⟨t, ht⟩ := h1
    exact ⟨t, by simpa using ht⟩
  by_contra hI
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨hdom, hic⟩ := hnorm P
  let TP := Localization.AtPrime P
  let LP := FractionRing TP
  let g : T →+* LP := (algebraMap TP LP).comp (algebraMap T TP)
  have hgy : ∀ y : S, IsUnit (g y) := by
    intro ⟨y, hyS⟩
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    have h1 : algebraMap T TP y = 0 :=
      (IsFractionRing.injective TP LP) (h0.trans (map_zero _).symm)
    obtain ⟨⟨s, hs⟩, hsy⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl TP y).mp h1
    have : s = 0 := (mem_nonZeroDivisors_iff.mp (hS hyS)).2 s hsy
    exact hs (this ▸ P.zero_mem)
  let χ : Ty →+* LP := IsLocalization.lift hgy
  have hχ : ∀ t, χ (algebraMap T Ty t) = g t := fun t ↦ IsLocalization.lift_eq hgy t
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective S x
  have hint : IsIntegral TP (χ (IsLocalization.mk' Ty a m)) :=
    IsIntegral.map_of_comp_eq (algebraMap T TP) χ
      (RingHom.ext fun t ↦ (hχ t).symm) hx
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := TP) (K := LP)).mp hint
  obtain ⟨⟨b, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z

  have hxy : IsLocalization.mk' Ty a m *
      algebraMap T Ty (m : T) = algebraMap T Ty a := IsLocalization.mk'_spec _ _ _
  have hχx : χ (IsLocalization.mk' Ty a m) * g (m : T) = g a := by
    rw [← hχ, ← hχ, ← map_mul, hxy]

  have hTP : algebraMap T TP (b * (m : T)) = algebraMap T TP (s * a) := by
    apply IsFractionRing.injective TP LP
    have hzs : algebraMap TP LP (IsLocalization.mk' TP b (⟨s, hs⟩ : P.primeCompl)) *
        g s = g b := by
      change algebraMap TP LP _ * algebraMap TP LP (algebraMap T TP s) =
        algebraMap TP LP (algebraMap T TP b)
      rw [← map_mul]
      exact congrArg _ (IsLocalization.mk'_spec TP b ⟨s, hs⟩)
    change g (b * (m : T)) = g (s * a)
    rw [map_mul, map_mul, ← hzs, ← hχx, hz]
    ring
  obtain ⟨⟨u, hu⟩, hux⟩ := (IsLocalization.eq_iff_exists P.primeCompl TP).mp hTP

  have hmem : u * s ∈ I := by
    refine ⟨u * b, ?_⟩
    change algebraMap T Ty (u * b) = (u * s) • IsLocalization.mk' Ty a m
    have hunit : IsUnit (algebraMap T Ty (m : T)) :=
      IsLocalization.map_units Ty m
    refine hunit.mul_left_injective ?_
    simp only [Algebra.smul_def]
    rw [mul_assoc, hxy, ← map_mul, ← map_mul]
    congr 1
    linear_combination hux
  exact (Ideal.IsPrime.mul_notMem hP.isPrime hu hs) (hle hmem)

end WeilConjectures.Etale
end

end
