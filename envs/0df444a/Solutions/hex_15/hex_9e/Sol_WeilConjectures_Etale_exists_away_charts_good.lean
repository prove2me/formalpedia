-- Prove2me | solution 1 for WeilConjectures.Etale.exists_away_charts_good
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:11:51.570103+00:00
-- url     : https://prove2.me/submissions/22e14b39-502d-4da0-80ef-9313454e0a40

import Mathlib
import Definitions.hex_69.hex_5d.Def_WeilConjectures_Etale_ChartGood
import Definitions.hex_10.hex_d0.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopGeometry
import Definitions.hex_55.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKChartFlatCoordinateList
import Definitions.hex_0e.hex_56.Def_WeilConjectures_PoincareDuality_TraceFKChartFlatStalk
import Theorems.hex_d1.hex_86.Thm_WeilConjectures_PoincareDuality_TraceFK_chart_quasiFiniteAt_of_zeroDim_fibre
import Theorems.hex_6b.hex_c6.Thm_WeilConjectures_PoincareDuality_TraceFK_geometryQfOpen_exists_flat_quasiFinite_away
import Theorems.hex_2f.hex_95.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_ringKrullDim_stalk_eq_of_isClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_away_charts_good`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.TraceFK

theorem geometryQfOpen_flat_localization_of_localRingHom
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (q : PrimeSpectrum B)
    (hflat : (Localization.localRingHom (q.comap (algebraMap A B)).asIdeal
      q.asIdeal (algebraMap A B) rfl).Flat) :
    Module.Flat A (Localization.AtPrime q.asIdeal) := by
  let p : PrimeSpectrum A := q.comap (algebraMap A B)
  let Ap := Localization.AtPrime p.asIdeal
  let Bq := Localization.AtPrime q.asIdeal
  let ψ : Ap →+* Bq :=
    Localization.localRingHom p.asIdeal q.asIdeal (algebraMap A B) rfl
  letI : Algebra Ap Bq := ψ.toAlgebra
  haveI : IsScalarTower A Ap Bq :=
    .of_algebraMap_eq fun x ↦
      (Localization.localRingHom_to_map p.asIdeal q.asIdeal (algebraMap A B) rfl x).symm
  letI : Module.Flat A Ap := IsLocalization.flat Ap p.asIdeal.primeCompl
  letI : Module.Flat Ap Bq := hflat
  exact Module.Flat.trans A Ap Bq

end WeilConjectures.PoincareDuality.TraceFK
end

end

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

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry IsLocalRing
open RingTheory.Sequence

namespace WeilConjectures.PoincareDuality.TraceFK

theorem geometryPointFlat_chart_localRingHom
    (K : Type) [Field K] (d : ℕ)
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap K B)))]
    (f : MvPolynomial (Fin d) K →ₐ[K] B) (q : PrimeSpectrum B)
    (hq : IsClosed ({q} : Set (PrimeSpectrum B)))
    (hz : ∀ i : Fin d, f (MvPolynomial.X i) ∈ q.asIdeal)
    (hreg : IsRegular (Localization.AtPrime q.asIdeal)
      (List.ofFn (fun i : Fin d ↦
        algebraMap B (Localization.AtPrime q.asIdeal) (f (MvPolynomial.X i))))) :
    (Localization.localRingHom (q.comap f.toRingHom).asIdeal q.asIdeal
      f.toRingHom rfl).Flat := by
  let r : PrimeSpectrum (MvPolynomial (Fin d) K) := q.comap f.toRingHom
  let R₀ := Localization.AtPrime r.asIdeal
  let S₀ := Localization.AtPrime q.asIdeal
  let ψ : R₀ →+* S₀ :=
    Localization.localRingHom r.asIdeal q.asIdeal f.toRingHom rfl
  let rs : List R₀ :=
    (List.ofFn (fun i : Fin d ↦ (MvPolynomial.X i : MvPolynomial (Fin d) K))).map
      (algebraMap (MvPolynomial (Fin d) K) R₀)
  haveI : SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))) :=
    smooth_polynomialSpaceMap K d
  obtain ⟨hR, hS, hdim⟩ := geometryPointFlat_specLocal_regular_dim d f q hq
  letI : IsRegularLocalRing R₀ := hR
  letI : IsRegularLocalRing S₀ := hS
  have hpoint : (chartFlat_originPoint K d).asIdeal = r.asIdeal :=
    geometryOriginIdeal_comap_eq_of_coordinates K d q.asIdeal f.toRingHom hz
  haveI : IsLocalization.AtPrime R₀ (chartFlat_originPoint K d).asIdeal := by
    simpa only [hpoint] using (inferInstance : IsLocalization.AtPrime R₀ r.asIdeal)
  have hgen : Ideal.ofList rs = maximalIdeal R₀ :=
    geometryOriginIdeal_ofList_localized K d R₀
  have hregR : IsRegular R₀ rs := by
    apply chartFlat_coordinateList_regular_atPrime K d r
    intro i
    exact hz i
  have hm (i : Fin d) :
      ψ (algebraMap (MvPolynomial (Fin d) K) R₀ (MvPolynomial.X i)) =
        algebraMap B S₀ (f (MvPolynomial.X i)) :=
    Localization.localRingHom_to_map r.asIdeal q.asIdeal f.toRingHom rfl _
  have hregS : IsRegular S₀ (rs.map ψ) := by
    simpa only [rs, List.map_map, List.map_ofFn, Function.comp_def, hm] using hreg
  change ψ.Flat
  exact chartFlat_ringHom_of_parameters ψ rs hgen hregR hregS hdim

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry IsLocalRing
open RingTheory.Sequence

namespace WeilConjectures.PoincareDuality.TraceFK

theorem geometryQfFibre_atPoint_of_quotient_zero
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] (q : PrimeSpectrum B)
    (hq : IsClosed ({q} : Set (PrimeSpectrum B)))
    (hzero : ringKrullDim (Localization.AtPrime q.asIdeal ⧸
      (q.comap (algebraMap A B)).asIdeal.map
        (algebraMap A (Localization.AtPrime q.asIdeal))) = 0) :
    Algebra.QuasiFiniteAt A q.asIdeal := by
  let p : PrimeSpectrum A := q.comap (algebraMap A B)
  let e := PrimeSpectrum.preimageHomeomorphFiber A B p
  let Q : PrimeSpectrum (p.asIdeal.Fiber B) := e ⟨q, rfl⟩
  have hback : Q.asIdeal.comap
      (Algebra.TensorProduct.includeRight : B →ₐ[A] p.asIdeal.Fiber B).toRingHom =
        q.asIdeal := by
    exact congrArg
      (fun z : (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p}) ↦ z.1.asIdeal)
      (e.symm_apply_apply ⟨q, rfl⟩)

  have hquot (r : PrimeSpectrum B) (hr : r = q) :
      ringKrullDim (Localization.AtPrime r.asIdeal ⧸
        (p.asIdeal.map (algebraMap A B)).map
          (algebraMap B (Localization.AtPrime r.asIdeal))) = 0 := by
    subst r
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    exact hzero
  have hd : ringKrullDim (Localization.AtPrime Q.asIdeal) = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv
      (Ideal.Fiber.algEquivAux₂ p.asIdeal Q.asIdeal).toRingEquiv]
    exact hquot
      (Q.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] p.asIdeal.Fiber B).toRingHom)
      (PrimeSpectrum.ext hback)
  apply chart_quasiFiniteAt_of_zeroDim_fibre q hq
  change Ring.KrullDimLE 0 (Localization.AtPrime Q.asIdeal)
  exact Ring.krullDimLE_iff.mpr hd.le

theorem geometryQfFibre_chart_quotient_zero
    (K : Type) [Field K] (d : ℕ)
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap K B)))]
    (f : MvPolynomial (Fin d) K →ₐ[K] B) (q : PrimeSpectrum B)
    (hq : IsClosed ({q} : Set (PrimeSpectrum B)))
    (hz : ∀ i : Fin d, f (MvPolynomial.X i) ∈ q.asIdeal)
    (hreg : IsRegular (Localization.AtPrime q.asIdeal)
      (List.ofFn (fun i : Fin d ↦
        algebraMap B (Localization.AtPrime q.asIdeal) (f (MvPolynomial.X i))))) :
    letI : Algebra (MvPolynomial (Fin d) K) B := f.toRingHom.toAlgebra
    ringKrullDim (Localization.AtPrime q.asIdeal ⧸
      (q.comap f.toRingHom).asIdeal.map
        (algebraMap (MvPolynomial (Fin d) K) (Localization.AtPrime q.asIdeal))) = 0 := by
  letI : Algebra (MvPolynomial (Fin d) K) B := f.toRingHom.toAlgebra
  letI : IsScalarTower K (MvPolynomial (Fin d) K) B := IsScalarTower.of_algHom f
  let S := Localization.AtPrime q.asIdeal
  let rs : List S := List.ofFn (fun i : Fin d ↦ algebraMap B S (f (MvPolynomial.X i)))
  haveI : SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))) :=
    smooth_polynomialSpaceMap K d
  obtain ⟨_, hS, _⟩ := geometryPointFlat_specLocal_regular_dim d f q hq
  letI : IsRegularLocalRing S := hS
  let eS := (Spec.stalkIso (CommRingCat.of B) q).commRingCatIsoToRingEquiv
  have hd : ringKrullDim S = d :=
    (ringKrullDim_eq_of_ringEquiv eS).symm.trans
      (SmoothOfRelativeDimension.ringKrullDim_stalk_eq_of_isClosed K
        (Spec.map (CommRingCat.ofHom (algebraMap K B))) d q hq)
  have hzrs : ringKrullDim (S ⧸ Ideal.ofList rs) = 0 :=
    chartFlat_quotient_zero_of_regular rs hreg
      (by simpa only [rs, List.length_ofFn] using hd)
  have hpoint : (q.comap f.toRingHom).asIdeal = (chartFlat_originPoint K d).asIdeal :=
    (geometryOriginIdeal_comap_eq_of_coordinates K d q.asIdeal f.toRingHom hz).symm
  have hI : (q.comap f.toRingHom).asIdeal.map
      (algebraMap (MvPolynomial (Fin d) K) S) = Ideal.ofList rs := by
    rw [hpoint, geometryOriginIdeal_origin_eq_ofList, Ideal.map_ofList, List.map_ofFn]
    apply congrArg Ideal.ofList
    apply congrArg List.ofFn
    funext i
    exact IsScalarTower.algebraMap_apply (MvPolynomial (Fin d) K) B S (MvPolynomial.X i)
  change ringKrullDim (S ⧸ _) = 0
  rw [hI]
  exact hzrs

theorem geometryQfFibre_chart_quasiFiniteAt
    (K : Type) [Field K] (d : ℕ)
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap K B)))]
    (f : MvPolynomial (Fin d) K →ₐ[K] B) (q : PrimeSpectrum B)
    (hq : IsClosed ({q} : Set (PrimeSpectrum B)))
    (hz : ∀ i : Fin d, f (MvPolynomial.X i) ∈ q.asIdeal)
    (hreg : IsRegular (Localization.AtPrime q.asIdeal)
      (List.ofFn (fun i : Fin d ↦
        algebraMap B (Localization.AtPrime q.asIdeal) (f (MvPolynomial.X i))))) :
    letI : Algebra (MvPolynomial (Fin d) K) B := f.toRingHom.toAlgebra
    Algebra.QuasiFiniteAt (MvPolynomial (Fin d) K) q.asIdeal := by
  letI : Algebra (MvPolynomial (Fin d) K) B := f.toRingHom.toAlgebra
  letI : IsScalarTower K (MvPolynomial (Fin d) K) B := IsScalarTower.of_algHom f
  letI : Algebra.FiniteType (MvPolynomial (Fin d) K) B :=
    Algebra.FiniteType.of_restrictScalars_finiteType K (MvPolynomial (Fin d) K) B
  exact geometryQfFibre_atPoint_of_quotient_zero q hq
    (geometryQfFibre_chart_quotient_zero K d f q hq hz hreg)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open RingTheory.Sequence

namespace WeilConjectures.PoincareDuality.TraceFK

theorem geometryQfChart_exists_flat_quasiFinite_principal
    (K : Type) [Field K] (d : ℕ)
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap K B)))]
    (f : MvPolynomial (Fin d) K →ₐ[K] B) (q : PrimeSpectrum B)
    (hq : IsClosed ({q} : Set (PrimeSpectrum B)))
    (hz : ∀ i : Fin d, f (MvPolynomial.X i) ∈ q.asIdeal)
    (hreg : IsRegular (Localization.AtPrime q.asIdeal)
      (List.ofFn (fun i : Fin d ↦
        algebraMap B (Localization.AtPrime q.asIdeal) (f (MvPolynomial.X i))))) :
    ∃ u : B, u ∉ q.asIdeal ∧
      ((algebraMap B (Localization.Away u)).comp f.toRingHom).Flat ∧
      ((algebraMap B (Localization.Away u)).comp f.toRingHom).QuasiFinite ∧
      Flat (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away u))) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom)) ∧
      LocallyQuasiFinite
        (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away u))) ≫
          Spec.map (CommRingCat.ofHom f.toRingHom)) ∧
      LocallyOfFinitePresentation
        (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away u))) ≫
          Spec.map (CommRingCat.ofHom f.toRingHom)) := by
  letI : Algebra (MvPolynomial (Fin d) K) B := f.toRingHom.toAlgebra
  letI : IsScalarTower K (MvPolynomial (Fin d) K) B := IsScalarTower.of_algHom f
  letI : Algebra.FiniteType (MvPolynomial (Fin d) K) B :=
    Algebra.FiniteType.of_restrictScalars_finiteType K (MvPolynomial (Fin d) K) B
  have hlocal := geometryPointFlat_chart_localRingHom K d f q hq hz hreg
  have hflat : Module.Flat (MvPolynomial (Fin d) K) (Localization.AtPrime q.asIdeal) :=
    geometryQfOpen_flat_localization_of_localRingHom q hlocal
  letI : Algebra.QuasiFiniteAt (MvPolynomial (Fin d) K) q.asIdeal :=
    geometryQfFibre_chart_quasiFiniteAt K d f q hq hz hreg
  obtain ⟨u, hu, hf, hqf⟩ :=
    geometryQfOpen_exists_flat_quasiFinite_away (A := MvPolynomial (Fin d) K) q hflat
  have he : (algebraMap B (Localization.Away u)).comp f.toRingHom =
      algebraMap (MvPolynomial (Fin d) K) (Localization.Away u) :=
    (IsScalarTower.algebraMap_eq (MvPolynomial (Fin d) K) B (Localization.Away u)).symm
  have hrf : ((algebraMap B (Localization.Away u)).comp f.toRingHom).Flat := by
    rw [he]
    exact RingHom.flat_algebraMap_iff.mpr hf
  have hrq : ((algebraMap B (Localization.Away u)).comp f.toRingHom).QuasiFinite := by
    rw [he]
    exact RingHom.quasiFinite_algebraMap.mpr hqf
  have hfp : ((algebraMap B (Localization.Away u)).comp f.toRingHom).FinitePresentation := by
    rw [he, RingHom.finitePresentation_algebraMap]
    exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨u, hu, hrf, hrq, ?_, ?_, ?_⟩
  · rw [← Spec.map_comp]
    exact Flat.SpecMap_iff.mpr hrf
  · rw [← Spec.map_comp]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).mpr hrq
  · rw [← Spec.map_comp]
    exact (LocallyOfFinitePresentation.SpecMap_iff _).mpr hfp

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry RingTheory.Sequence

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- A common basic open on which finitely many centred charts are flat and quasi-finite -/
theorem _root_.solution (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (d : ℕ) [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap K B)))]
    {ι : Type} [Finite ι] (h : ι → (MvPolynomial (Fin d) K →ₐ[K] B))
    (q : PrimeSpectrum B) (hq : IsClosed ({q} : Set (PrimeSpectrum B)))
    (hz : ∀ k i, h k (MvPolynomial.X i) ∈ q.asIdeal)
    (hreg : ∀ k, IsRegular (Localization.AtPrime q.asIdeal)
      (List.ofFn (fun i : Fin d ↦ algebraMap B (Localization.AtPrime q.asIdeal) (h k (MvPolynomial.X i))))) :
    ∃ t : B, t ∉ q.asIdeal ∧
      ∀ k, ChartGood ((IsScalarTower.toAlgHom K B (Localization.Away t)).comp (h k)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  choose u hu hgood using fun k =>
    WeilConjectures.PoincareDuality.TraceFK.geometryQfChart_exists_flat_quasiFinite_principal K d (h k) q hq
      (hz k) (hreg k)
  let t : B := ∏ k, u k
  have ht : t ∉ q.asIdeal := by
    have : t ∈ q.asIdeal.primeCompl := prod_mem fun k _ => hu k
    exact this
  refine ⟨t, ht, fun k => ?_⟩
  obtain ⟨-, -, hf, hqf, hfp⟩ := hgood k
  have hut : IsUnit (algebraMap B (Localization.Away t) (u k)) :=
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)))
      (IsLocalization.Away.algebraMap_isUnit t)
  let ψ : Localization.Away (u k) →+* Localization.Away t := IsLocalization.Away.lift (u k) hut
  have hcomp : ψ.comp (algebraMap B (Localization.Away (u k))) = algebraMap B (Localization.Away t) :=
    IsLocalization.Away.lift_comp (u k) hut
  have e1 : Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away t))) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (u k)))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp]
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ)) := by
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (u k))))) := by
      rw [← e1]; exact IsOpenImmersion.of_isLocalization t
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (u k))))) :=
      IsOpenImmersion.of_isLocalization (u k)
    exact IsOpenImmersion.of_comp _ (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (u k)))))
  have e : Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B (Localization.Away t)).comp (h k)).toRingHom) =
      Spec.map (CommRingCat.ofHom ψ) ≫ (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (u k)))) ≫
        Spec.map (CommRingCat.ofHom (h k).toRingHom)) := by
    rw [← Category.assoc, ← e1, ← Spec.map_comp]
    rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> infer_instance

end WeilConjectures.Etale
end

end
