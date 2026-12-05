-- Prove2me | Definitions.hex_f2.hex_7e.Def_WeilConjectures_Etale_P1VanishRing
-- name    : WeilConjectures_Etale_P1VanishRing
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:06.234075+00:00
-- url     : https://prove2.me/theorems/f27e2c5e-9551-583b-a9eb-4af7aa1cdb95
-- title:
--   Reductions of polynomial and Laurent rings
-- statement:
--   For a ring $A$ and an ideal $I$: `chartQuotIso A I` is the isomorphism $\operatorname{Spec}(A/I)[T]\cong\operatorname{Spec}A[T]/IA[T]$ (instance); `Xpow R k` the element $T^k$ of the powers of $T$; the Laurent map $A[T,T^{-1}]\to(A/I)[T,T^{-1}]$ is surjective with kernel $IA[T,T^{-1}]$, giving `laurentQuotEquiv` and the isomorphism of spectra `laurentQuotIso` (instance).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7a.hex_17.Def_WeilConjectures_Etale_HenselianSpecSections
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Reductions of polynomial and Laurent rings -/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial

namespace WeilConjectures.Etale.P1Vanish

universe u

open ProjLine

variable (A : Type u) [CommRing A] (I : Ideal A)

/-- `Spec (A/I)[T] ≅ Spec A[T]/I A[T]`. -/
abbrev chartQuotIso :
    Spec (CommRingCat.of (Polynomial (A ⧸ I))) ⟶
      Spec (CommRingCat.of (Polynomial A ⧸ I.map (C : A →+* Polynomial A))) :=
  Spec.map (I.polynomialQuotientEquivQuotientPolynomial.symm.toCommRingCatIso.hom)

/-- The chart reduction map is an isomorphism. Registered as an instance. -/
instance instIsIsoSchemeChartQuotIso : IsIso (chartQuotIso A I) := by
  unfold chartQuotIso; infer_instance

theorem chartQuotIso_comp :
    chartQuotIso A I ≫ HenselPair.specMk (I.map (C : A →+* Polynomial A)) =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap A (A ⧸ I)))) := by
  rw [chartQuotIso, HenselPair.specMk, ← Spec.map_comp]
  congr 1

/-- The element `T^k` of the submonoid of powers of `T`. -/
abbrev Xpow (R : Type u) [CommRing R] (k : ℕ) : Submonoid.powers (X : Polynomial R) :=
  ⟨X ^ k, k, rfl⟩

lemma laurentMap_mk' (p : Polynomial A) (k : ℕ) :
    laurentMap A (A ⧸ I) (IsLocalization.mk' (LaurentRing A) p (Xpow A k)) =
      IsLocalization.mk' (LaurentRing (A ⧸ I)) (p.map (algebraMap A (A ⧸ I))) (Xpow (A ⧸ I) k) := by
  rw [laurentMap, IsLocalization.map_mk']
  congr 1
  apply Subtype.ext
  simp

theorem laurentMap_surjective : Function.Surjective (laurentMap A (A ⧸ I)) := by
  intro y
  obtain ⟨⟨p', s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (X : Polynomial (A ⧸ I))) y
  obtain ⟨k, hk⟩ := s.2
  obtain rfl : s = Xpow (A ⧸ I) k := Subtype.ext hk.symm
  obtain ⟨p, rfl⟩ := Polynomial.map_surjective (algebraMap A (A ⧸ I))
    Ideal.Quotient.mk_surjective p'
  exact ⟨_, laurentMap_mk' A I p k⟩

theorem ker_laurentMap : RingHom.ker (laurentMap A (A ⧸ I)) = I.map (laurentBase A) := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective
      (Submonoid.powers (X : Polynomial A)) x
    obtain ⟨k, hk⟩ := s.2
    obtain rfl : s = Xpow A k := Subtype.ext hk.symm
    change laurentMap A (A ⧸ I) (IsLocalization.mk' (LaurentRing A) p (Xpow A k)) = 0 at hx
    change IsLocalization.mk' (LaurentRing A) p (Xpow A k) ∈ _
    rw [laurentMap_mk', IsLocalization.mk'_eq_zero_iff] at hx
    obtain ⟨⟨m, j, rfl⟩, hm⟩ := hx
    have hmem : p * X ^ j ∈ I.map (C : A →+* Polynomial A) := by
      rw [← Ideal.mk_ker (I := I), ← Polynomial.ker_mapRingHom, RingHom.mem_ker]
      simpa [mul_comm] using hm
    have e : IsLocalization.mk' (LaurentRing A) p (Xpow A k) =
        algebraMap (Polynomial A) (LaurentRing A) (p * X ^ j) *
          IsLocalization.mk' (LaurentRing A) (1 : Polynomial A) (Xpow A k * Xpow A j) := by
      rw [← IsLocalization.mk'_eq_mul_mk'_one]
      exact (IsLocalization.mk'_cancel (S := LaurentRing A) p (Xpow A k) (Xpow A j)).symm
    rw [e]
    refine Ideal.mul_mem_right _ _ ?_
    have : I.map (laurentBase A) =
        (I.map (C : A →+* Polynomial A)).map (algebraMap (Polynomial A) (LaurentRing A)) := by
      rw [Ideal.map_map]
    rw [this]
    exact Ideal.mem_map_of_mem _ hmem
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change laurentMap A (A ⧸ I) (algebraMap (Polynomial A) (LaurentRing A) (C a)) = 0
    rw [laurentMap_algebraMap, Polynomial.map_C, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero, map_zero]

/-- `A[T, T⁻¹] / I ≃ (A/I)[T, T⁻¹]`. -/
def laurentQuotEquiv : LaurentRing A ⧸ I.map (laurentBase A) ≃+* LaurentRing (A ⧸ I) :=
  (Ideal.quotEquivOfEq (ker_laurentMap A I).symm).trans
    (RingHom.quotientKerEquivOfSurjective (laurentMap_surjective A I))

/-- The isomorphism of spectra induced by the Laurent reduction. -/
abbrev laurentQuotIso :
    Spec (CommRingCat.of (LaurentRing (A ⧸ I))) ⟶
      Spec (CommRingCat.of (LaurentRing A ⧸ I.map (laurentBase A))) :=
  Spec.map (laurentQuotEquiv A I).toCommRingCatIso.hom

/-- The Laurent reduction of spectra is an isomorphism. Registered as an instance. -/
instance instIsIsoSchemeLaurentQuotIso : IsIso (laurentQuotIso A I) := by
  unfold laurentQuotIso; infer_instance

theorem laurentQuotIso_comp :
    laurentQuotIso A I ≫ HenselPair.specMk (I.map (laurentBase A)) =
      Spec.map (CommRingCat.ofHom (laurentMap A (A ⧸ I))) := by
  rw [laurentQuotIso, HenselPair.specMk, ← Spec.map_comp]
  rfl

end WeilConjectures.Etale.P1Vanish


