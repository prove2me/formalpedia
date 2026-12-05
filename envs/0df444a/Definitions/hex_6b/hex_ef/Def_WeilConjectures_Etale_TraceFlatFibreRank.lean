-- Prove2me | Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank
-- name    : WeilConjectures_Etale_TraceFlatFibreRank
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:42.403444+00:00
-- url     : https://prove2.me/theorems/6bef4527-9527-5f5c-b87e-fca5498d8f8a
-- title:
--   Weights of points of a finite algebra over an algebraically closed field
-- statement:
--   Let $K$ be algebraically closed and $R$ a finite $K$-algebra.
--   - `pointPrimeEquiv K R`: $K$-algebra maps $R\to K$ correspond to primes of $R$ (by kernels).
--   - `pointWeight β`: the $K$-dimension of the localization of $R$ at the prime of $\beta$; the weights sum to $\dim_KR$.
--   - For $f$ finite flat with geometric fibre $\operatorname{Spec}B$, the rank of $f$ at $s$ is $\dim_KB$; `geometricFibrePoints f s ψ e he`: fibre points of $f$ over $s$ as $K$-points of $B$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Weights of points of a finite algebra over an algebraically closed field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

section Algebra

variable (K R : Type*) [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R] [Module.Finite K R]

/-- `K`-points of a finite `K`-algebra correspond to its prime ideals. -/
def pointPrimeEquiv : (R →ₐ[K] K) ≃ PrimeSpectrum R := by
  refine Equiv.ofBijective (fun β ↦ ⟨RingHom.ker β.toRingHom, RingHom.ker_isPrime _⟩) ⟨?_, ?_⟩
  · intro β γ h
    have hk : RingHom.ker β.toRingHom = RingHom.ker γ.toRingHom := congrArg PrimeSpectrum.asIdeal h
    ext r
    have hm : r - algebraMap K R (β r) ∈ RingHom.ker β.toRingHom := by
      change β (r - algebraMap K R (β r)) = 0
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    rw [hk] at hm
    change γ (r - algebraMap K R (β r)) = 0 at hm
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hm
    exact hm.symm
  · intro p
    have hp : p.asIdeal.comap (algebraMap K R) = RingHom.ker (algebraMap K K) := by
      letI : (p.asIdeal.comap (algebraMap K R)).IsPrime :=
        Ideal.comap_isPrime _ p.asIdeal
      rw [Ideal.eq_bot_of_prime (p.asIdeal.comap (algebraMap K R)), Algebra.algebraMap_self]
      ext x
      simp [RingHom.mem_ker]
    obtain ⟨β, hβ⟩ := exists_algHom_ker_eq p.asIdeal hp
    exact ⟨β, PrimeSpectrum.ext hβ⟩

variable {K R}

/-- The length of the local ring at a `K`-point of a finite `K`-algebra. -/
def pointWeight (β : R →ₐ[K] K) : ℕ :=
  Module.finrank K (Localization.AtPrime ((pointPrimeEquiv K R β).asIdeal))

theorem finsum_pointWeight : (∑ᶠ β : R →ₐ[K] K, pointWeight β) = Module.finrank K R := by
  classical
  letI : IsArtinianRing R := isArtinian_of_tower K inferInstance
  letI : Fintype (PrimeSpectrum R) := Fintype.ofFinite _
  calc
    (∑ᶠ β : R →ₐ[K] K, pointWeight β) =
        ∑ᶠ p : PrimeSpectrum R, Module.finrank K (Localization.AtPrime p.asIdeal) :=
      finsum_comp_equiv (pointPrimeEquiv K R)
        (f := fun p ↦ Module.finrank K (Localization.AtPrime p.asIdeal))
    _ = Module.finrank K R := by
      rw [finsum_eq_sum_of_fintype]
      exact (IsArtinianRing.finrank_eq_sum_primeSpectrum R K).symm

end Algebra

section Scheme

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] [Flat f]
variable {K : Type} [Field K] (s : Spec (.of K) ⟶ Y)

theorem finrank_geometricFibre_of_spec {B : CommRingCat.{0}} (ψ : CommRingCat.of K ⟶ B)
    (e : pullback s f ≅ Spec B)
    (he : e.hom ≫ Spec.map ψ = pullback.fst s f) :
    f.finrank (s default) = ψ.hom.finrank default := by
  have hmap : Spec.map ψ = e.inv ≫ pullback.fst s f := by
    rw [← he, Iso.inv_hom_id_assoc]
  have hfin : IsFinite (Spec.map ψ) := by rw [hmap]; infer_instance
  have hflat : Flat (Spec.map ψ) := by rw [hmap]; infer_instance
  rw [← f.finrank_pullback_fst s, ← he, Scheme.Hom.finrank_comp_left_of_isIso,
    Scheme.Hom.finrank_SpecMap_eq_finrank ((IsFinite.SpecMap_iff _).1 hfin) (Flat.SpecMap_iff.1 hflat)]
  exact congrArg ψ.hom.finrank (Subsingleton.elim _ _)

end Scheme

section Points

variable {X Y : Scheme.{0}} (f : X ⟶ Y) {K : Type} [Field K]
  (s : Spec (.of K) ⟶ Y)

/-- Fibre points of a finite morphism as `K`-points of the fibre algebra. -/
def geometricFibrePoints {B : CommRingCat.{0}} (ψ : CommRingCat.of K ⟶ B)
    (e : pullback s f ≅ Spec B)
    (he : e.hom ≫ Spec.map ψ = pullback.fst s f) :
    letI : Algebra K B := ψ.hom.toAlgebra
    FibPt f s ≃ (B →ₐ[K] K) := by
  letI : Algebra K B := ψ.hom.toAlgebra
  have hq : e.inv ≫ pullback.fst s f = Spec.map ψ := by
    rw [← he, Iso.inv_hom_id_assoc]
  let E : FibPt f s ≃ {t : Spec (.of K) ⟶ Spec B // t ≫ Spec.map ψ = 𝟙 _} :=
    { toFun := fun t ↦ ⟨pullback.lift (𝟙 _) t.val (by simpa using t.property.symm) ≫ e.hom,
        by rw [Category.assoc, he, pullback.lift_fst]⟩
      invFun := fun t ↦ ⟨(t.val ≫ e.inv) ≫ pullback.snd s f, by
        have ht : (t.val ≫ e.inv) ≫ pullback.fst s f = 𝟙 _ := by
          rw [Category.assoc, hq, t.property]
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, ht, Category.id_comp]⟩
      left_inv := fun t ↦ by
        apply Subtype.ext
        change ((_ ≫ e.hom) ≫ e.inv) ≫ pullback.snd s f = t.val
        rw [Category.assoc _ e.hom e.inv, e.hom_inv_id, Category.comp_id, pullback.lift_snd]
      right_inv := fun t ↦ by
        apply Subtype.ext
        apply (cancel_mono e.inv).1
        rw [Category.assoc, e.hom_inv_id, Category.comp_id]
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.assoc, hq, t.property]
        · rw [pullback.lift_snd] }
  let E' : {t : Spec (.of K) ⟶ Spec B // t ≫ Spec.map ψ = 𝟙 _} ≃ (B →ₐ[K] K) :=
    { toFun := fun t ↦
        { (Spec.preimage t.val).hom with
          commutes' := fun k ↦ by
            have h : ψ ≫ Spec.preimage t.val = 𝟙 _ := Spec.map_injective (by
              rw [Spec.map_comp, Spec.map_preimage, t.property, Spec.map_id])
            exact congrArg (fun r : CommRingCat.of K ⟶ CommRingCat.of K ↦ r.hom k) h }
      invFun := fun β ↦ ⟨Spec.map (CommRingCat.ofHom β.toRingHom), by
        rw [← Spec.map_comp, ← Spec.map_id]
        congr 1
        ext k
        exact β.commutes k⟩
      left_inv := fun t ↦ Subtype.ext (Spec.map_preimage _)
      right_inv := fun β ↦ by
        ext b
        change (Spec.preimage (Spec.map (CommRingCat.ofHom β.toRingHom))).hom b = β b
        rw [Spec.preimage_map]
        rfl }
  exact E.trans E'

variable [IsFinite f] [Flat f] [IsAlgClosed K]

end Points

end WeilConjectures.Etale.TraceFlat


