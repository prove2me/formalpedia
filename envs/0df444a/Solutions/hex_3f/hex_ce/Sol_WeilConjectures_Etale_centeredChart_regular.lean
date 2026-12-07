-- Prove2me | solution 1 for WeilConjectures.Etale.centeredChart_regular
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:11:46.401952+00:00
-- url     : https://prove2.me/submissions/a54d0ae5-5604-48cf-a12f-87770041c30e

import Mathlib
import Definitions.hex_10.hex_d0.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopGeometry
import Definitions.hex_55.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKChartFlatCoordinateList
import Theorems.hex_2f.hex_95.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_ringKrullDim_stalk_eq_of_isClosed
import Theorems.hex_0d.hex_22.Thm_AlgebraicGeometry_Smooth_isRegularLocalRing_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.centeredChart_regular`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing
namespace WeilConjectures.PoincareDuality.TraceFK

theorem chartFlat_stalk_dims_closed
    {k : Type} [Field k] {X Y : Scheme.{0}} (d : ℕ)
    (a : X ⟶ Spec (CommRingCat.of k)) (b : Y ⟶ Spec (CommRingCat.of k))
    [SmoothOfRelativeDimension d a] [SmoothOfRelativeDimension d b]
    (f : X ⟶ Y) (hf : f ≫ b = a) (x : X) (hx : IsClosed ({x} : Set X)) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) := by
  haveI : Smooth a := SmoothOfRelativeDimension.smooth d a
  haveI : Smooth b := SmoothOfRelativeDimension.smooth d b
  haveI : LocallyOfFiniteType (f ≫ b) := hf.symm ▸ (inferInstance : LocallyOfFiniteType a)
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f b
  haveI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace b
  have hy : IsClosed ({f x} : Set Y) := f.closePoints_subset_preimage_closedPoints hx
  exact (SmoothOfRelativeDimension.ringKrullDim_stalk_eq_of_isClosed k a d x hx).trans
    (SmoothOfRelativeDimension.ringKrullDim_stalk_eq_of_isClosed k b d (f x) hy).symm

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

open private WeilConjectures.PoincareDuality.TraceFK.chartFlat_polynomialXQuotientEquiv from Definitions.hex_55.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKChartFlatCoordinateList

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open RingTheory.Sequence
open scoped Pointwise

namespace WeilConjectures.PoincareDuality.TraceFK
open private chartFlat_polynomialXQuotientEquiv from Definitions.hex_55.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKChartFlatCoordinateList

private theorem chartFlat_weaklyRegular_ringEquiv
    {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (rs : List R) :
    IsWeaklyRegular R rs ↔ IsWeaklyRegular S (rs.map e) := by
  apply e.toAddEquiv.isWeaklyRegular_congr
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_same.mpr
  intro r _ x
  change e (r * x) = e r * e x
  exact e.map_mul r x

private theorem chartFlat_polynomialXQuotientEquiv_mk
    (R : Type*) [CommRing R] (p : Polynomial R) :
    chartFlat_polynomialXQuotientEquiv R
      (Ideal.Quotient.mk
        ((Polynomial.X : Polynomial R) • (⊤ : Ideal (Polynomial R))) p) =
      p.eval 0 := by
  simpa only [chartFlat_polynomialXQuotientEquiv,
    RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv] using
    (Polynomial.quotientSpanXSubCAlgEquiv_mk (0 : R) p)

private theorem chartFlat_weaklyRegular_polynomial_cons
    {R : Type*} [CommRing R] (rs : List R) (hr : IsWeaklyRegular R rs) :
    IsWeaklyRegular (Polynomial R)
      ((Polynomial.X : Polynomial R) :: rs.map Polynomial.C) := by
  let e := chartFlat_polynomialXQuotientEquiv R
  have hc (r : R)
      (z : QuotSMulTop (Polynomial.X : Polynomial R) (Polynomial R)) :
      e ((Polynomial.C r) • z) = r • e z := by
    change e ((Ideal.Quotient.mk _ (Polynomial.C r)) * z) = r * e z
    rw [map_mul, chartFlat_polynomialXQuotientEquiv_mk, Polynomial.eval_C]
  have htail : IsWeaklyRegular
      (QuotSMulTop (Polynomial.X : Polynomial R) (Polynomial R))
      (rs.map Polynomial.C) := by
    apply (e.toAddEquiv.isWeaklyRegular_congr
      (List.forall₂_map_left_iff.mpr
        (List.forall₂_same.mpr (fun r _ z ↦ hc r z)))).mpr
    exact hr
  apply IsWeaklyRegular.cons _ htail
  intro p q hpq
  exact (Polynomial.isRegular_X (R := R)).1 hpq

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false

open IsLocalRing

namespace WeilConjectures.PoincareDuality.TraceFK

theorem geometryOriginIdeal_ofList_eq_idealOfVars
    (R : Type*) [CommRing R] (d : ℕ) :
    Ideal.ofList (List.ofFn (fun i : Fin d ↦
      (MvPolynomial.X i : MvPolynomial (Fin d) R))) =
      MvPolynomial.idealOfVars (Fin d) R := by
  apply congrArg (Ideal.span : Set (MvPolynomial (Fin d) R) →
    Ideal (MvPolynomial (Fin d) R))
  ext p
  exact List.mem_ofFn' (fun i : Fin d ↦
    (MvPolynomial.X i : MvPolynomial (Fin d) R)) p

theorem geometryOriginIdeal_origin_eq_ofList
    (R : Type*) [CommRing R] [IsDomain R] (d : ℕ) :
    (chartFlat_originPoint R d).asIdeal =
      Ideal.ofList (List.ofFn (fun i : Fin d ↦
        (MvPolynomial.X i : MvPolynomial (Fin d) R))) := by
  change RingHom.ker
      (MvPolynomial.constantCoeff : MvPolynomial (Fin d) R →+* R) = _
  exact ((geometryOriginIdeal_ofList_eq_idealOfVars R d).trans
    (WeilConjectures.ArtinApprox.idealOfVars_eq_ker (σ := Fin d) (R := R))).symm

theorem geometryOriginIdeal_origin_isMaximal
    (K : Type*) [Field K] (d : ℕ) :
    (chartFlat_originPoint K d).asIdeal.IsMaximal := by
  rw [geometryOriginIdeal_origin_eq_ofList,
    geometryOriginIdeal_ofList_eq_idealOfVars]
  infer_instance

theorem geometryOriginIdeal_ofList_localized
    (R : Type*) [CommRing R] [IsDomain R] (d : ℕ)
    (L : Type*) [CommRing L] [Algebra (MvPolynomial (Fin d) R) L]
    [IsLocalization.AtPrime L (chartFlat_originPoint R d).asIdeal] [IsLocalRing L] :
    Ideal.ofList
      ((List.ofFn (fun i : Fin d ↦ (MvPolynomial.X i : MvPolynomial (Fin d) R))).map
        (algebraMap (MvPolynomial (Fin d) R) L)) = maximalIdeal L := by
  rw [← Ideal.map_ofList, ← geometryOriginIdeal_origin_eq_ofList R d]
  exact IsLocalization.AtPrime.map_eq_maximalIdeal (chartFlat_originPoint R d).asIdeal L

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false

open IsLocalRing

namespace WeilConjectures.PoincareDuality.TraceFK

theorem geometryOriginIdeal_comap_eq_of_coordinates
    (K : Type*) [Field K] (d : ℕ)
    {B : Type*} [CommRing B] (q : Ideal B) [q.IsPrime]
    (f : MvPolynomial (Fin d) K →+* B)
    (hz : ∀ i : Fin d, f (MvPolynomial.X i) ∈ q) :
    (chartFlat_originPoint K d).asIdeal = q.comap f := by
  have hqf : (q.comap f).IsPrime := inferInstance
  refine (geometryOriginIdeal_origin_isMaximal K d).eq_of_le hqf.ne_top ?_
  rw [geometryOriginIdeal_origin_eq_ofList]
  change Ideal.span {p : MvPolynomial (Fin d) K |
      p ∈ List.ofFn (fun i : Fin d ↦ (MvPolynomial.X i : MvPolynomial (Fin d) K))} ≤
    q.comap f
  rw [Ideal.span_le]
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  exact hz i

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.TraceFK

theorem geometryPointFlat_specMap_over
    {K : Type} [Field K] {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K A)) =
        Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact f.comp_algebraMap

theorem geometryPointFlat_specLocal_regular_dim
    {K : Type} [Field K] {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (d : ℕ)
    [SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap K B)))]
    (f : A →ₐ[K] B) (q : PrimeSpectrum B)
    (hq : IsClosed ({q} : Set (PrimeSpectrum B))) :
    IsRegularLocalRing (Localization.AtPrime (q.comap f.toRingHom).asIdeal) ∧
      IsRegularLocalRing (Localization.AtPrime q.asIdeal) ∧
      ringKrullDim (Localization.AtPrime q.asIdeal) =
        ringKrullDim (Localization.AtPrime (q.comap f.toRingHom).asIdeal) := by
  let X : Scheme.{0} := Spec (CommRingCat.of B)
  let Y : Scheme.{0} := Spec (CommRingCat.of A)
  let a : X ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K B))
  let b : Y ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K A))
  let g : X ⟶ Y := Spec.map (CommRingCat.ofHom f.toRingHom)
  let r : PrimeSpectrum A := q.comap f.toRingHom
  haveI : Smooth a := SmoothOfRelativeDimension.smooth d a
  haveI : Smooth b := SmoothOfRelativeDimension.smooth d b
  have hfac : g ≫ b = a := geometryPointFlat_specMap_over f
  have hd := chartFlat_stalk_dims_closed d a b g hfac q hq
  change ringKrullDim (X.presheaf.stalk q) =
    ringKrullDim (Y.presheaf.stalk r) at hd
  letI : IsRegularLocalRing (X.presheaf.stalk q) :=
    Smooth.isRegularLocalRing_stalk (f := a) q
  letI : IsRegularLocalRing (Y.presheaf.stalk r) :=
    Smooth.isRegularLocalRing_stalk (f := b) r
  let eX := (Spec.stalkIso (CommRingCat.of B) q).commRingCatIsoToRingEquiv
  let eY := (Spec.stalkIso (CommRingCat.of A) r).commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv eY, IsRegularLocalRing.of_ringEquiv eX, ?_⟩
  exact (ringKrullDim_eq_of_ringEquiv eX).symm.trans
    (hd.trans (ringKrullDim_eq_of_ringEquiv eY))

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing RingTheory.Sequence
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The coordinates of a centred flat chart form a regular system of parameters -/
theorem _root_.solution (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (d : ℕ) [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap K B)))]
    (f : MvPolynomial (Fin d) K →ₐ[K] B) (hf : Flat (Spec.map (CommRingCat.ofHom f.toRingHom)))
    (q : PrimeSpectrum B) (hq : IsClosed ({q} : Set (PrimeSpectrum B)))
    (hz : ∀ i : Fin d, f (MvPolynomial.X i) ∈ q.asIdeal) :
    IsRegular (Localization.AtPrime q.asIdeal)
        (List.ofFn (fun i : Fin d ↦ algebraMap B (Localization.AtPrime q.asIdeal) (f (MvPolynomial.X i)))) ∧
      ringKrullDim (Localization.AtPrime q.asIdeal) = d := by
  let r : PrimeSpectrum (MvPolynomial (Fin d) K) := q.comap f.toRingHom
  let R₀ := Localization.AtPrime r.asIdeal
  let S₀ := Localization.AtPrime q.asIdeal
  let ψ : R₀ →+* S₀ := Localization.localRingHom r.asIdeal q.asIdeal f.toRingHom rfl
  have : SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))) :=
    smooth_polynomialSpaceMap K d
  obtain ⟨hR, hS, hdim⟩ := geometryPointFlat_specLocal_regular_dim d f q hq
  have : IsRegularLocalRing R₀ := hR

  have hst : ((Spec.map (CommRingCat.ofHom f.toRingHom)).stalkMap q).hom.Flat :=
    Flat.stalkMap (Spec.map (CommRingCat.ofHom f.toRingHom)) q
  have hψ : ψ.Flat :=
    (RingHom.Flat.respectsIso.arrow_mk_iso_iff
      (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom f.toRingHom) q)).mp hst

  let rs : List R₀ :=
    (List.ofFn (fun i : Fin d ↦ (MvPolynomial.X i : MvPolynomial (Fin d) K))).map
      (algebraMap (MvPolynomial (Fin d) K) R₀)
  have hpoint : (chartFlat_originPoint K d).asIdeal = r.asIdeal :=
    geometryOriginIdeal_comap_eq_of_coordinates K d q.asIdeal f.toRingHom hz
  have : IsLocalization.AtPrime R₀ (chartFlat_originPoint K d).asIdeal := by
    simpa only [hpoint] using (inferInstance : IsLocalization.AtPrime R₀ r.asIdeal)
  have hgen : Ideal.ofList rs = maximalIdeal R₀ := geometryOriginIdeal_ofList_localized K d R₀
  have hregR : IsRegular R₀ rs := by
    apply chartFlat_coordinateList_regular_atPrime K d r
    intro i
    exact hz i
  have hm (i : Fin d) :
      ψ (algebraMap (MvPolynomial (Fin d) K) R₀ (MvPolynomial.X i)) =
        algebraMap B S₀ (f (MvPolynomial.X i)) :=
    Localization.localRingHom_to_map r.asIdeal q.asIdeal f.toRingHom rfl _
  have hlist : rs.map ψ =
      List.ofFn (fun i : Fin d ↦ algebraMap B S₀ (f (MvPolynomial.X i))) := by
    simp only [rs, List.map_ofFn, Function.comp_def, hm]

  let _ : Algebra R₀ S₀ := ψ.toAlgebra
  have : Module.Flat R₀ S₀ := hψ
  have hw : IsWeaklyRegular S₀ (rs.map (algebraMap R₀ S₀)) := hregR.toIsWeaklyRegular.of_flat
  have hw' : IsWeaklyRegular S₀
      (List.ofFn (fun i : Fin d ↦ algebraMap B S₀ (f (MvPolynomial.X i)))) := by
    rw [← hlist]; exact hw
  refine ⟨(IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal ?_).mpr hw', ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S₀ q.asIdeal _).mpr (hz i)
  · have hdimR : ringKrullDim R₀ = rs.length := by
      let _ : Field (R₀ ⧸ maximalIdeal R₀) := Ideal.Quotient.field _
      have h := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hregR
      rw [hgen, ringKrullDim_eq_zero_of_field, zero_add] at h
      exact h.symm
    rw [hdim, hdimR]
    simp [rs]

end WeilConjectures.Etale
end

end
