-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etalePoint_of_etale_algClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:11.315866+00:00
-- url     : https://prove2.me/submissions/a25ccadd-3435-49b7-9006-ee01a9ffc9c0

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etalePoint_of_etale_algClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

/-- Every point of an étale algebra over an algebraically closed field is a rational point with étale section -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (h : Etale (Spec.map (CommRingCat.ofHom (algebraMap K B))))
    (s : Spec (.of B)) :
    ∃ φ : B →ₐ[K] K, Etale (Spec.map (CommRingCat.ofHom φ.toRingHom)) ∧
      s ∈ Set.range (Spec.map (CommRingCat.ofHom φ.toRingHom)).base := by
  have hE : Algebra.Etale K B :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp h)
  let p : Ideal B := s.asIdeal
  haveI : p.IsPrime := s.isPrime
  haveI := Algebra.FormallyUnramified.finite_of_free K B
  haveI : IsArtinianRing B := isArtinian_of_tower K inferInstance
  haveI : p.IsMaximal := IsArtinianRing.isMaximal_of_isPrime p
  letI : Field (B ⧸ p) := Ideal.Quotient.field p
  have hbij : Function.Bijective (algebraMap K (B ⧸ p)) := IsSepClosed.algebraMap_bijective K (B ⧸ p)
  let e : K ≃ₐ[K] B ⧸ p := AlgEquiv.ofBijective (Algebra.ofId K (B ⧸ p)) hbij
  let φ : B →ₐ[K] K := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K p)
  refine ⟨φ, ?_, ?_⟩
  · rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    letI : Algebra B K := φ.toRingHom.toAlgebra
    haveI : IsScalarTower K B K := IsScalarTower.of_algebraMap_eq (fun k => (φ.commutes k).symm)
    have : Algebra.Etale B K := Algebra.Etale.of_restrictScalars K B K
    exact RingHom.etale_algebraMap.mpr this
  · refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    apply PrimeSpectrum.ext
    change Ideal.comap φ.toRingHom ⊥ = p
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    change e.symm (Ideal.Quotient.mk p x) = 0 ↔ x ∈ p
    rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

end WeilConjectures.Etale
end

end
