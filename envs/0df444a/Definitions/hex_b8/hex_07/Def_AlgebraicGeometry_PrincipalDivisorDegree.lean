-- Prove2me | Definitions.hex_b8.hex_07.Def_AlgebraicGeometry_PrincipalDivisorDegree
-- name    : AlgebraicGeometry_PrincipalDivisorDegree
-- status  : Definition
-- author  : @tomasz
-- created : 2026-12-03T00:05:49.661555+00:00
-- url     : https://prove2.me/theorems/b807c940-eb3a-5dcf-81ff-281fa780489e
-- title:
--   The degree of a principal divisor
-- statement:
--   A nonconstant rational function gives a finite flat map to the projective line. The degrees of the zero and pole fibers coincide and give the product formula.
-- source:
--   Stacks Project, Theorem 59.68.1 and Section 33.44, https://stacks.math.columbia.edu/tag/03RH.

import Definitions.hex_d0.hex_3d.Def_AlgebraicGeometry_EtaleCohomologyRestrictionComposition
import Definitions.hex_7a.hex_83.Def_AlgebraicGeometry_EtaleFieldUnitsGalois
import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Definitions.hex_45.hex_56.Def_AlgebraicGeometry_EtaleTwoAffineFilteredCohomology
import Definitions.hex_ee.hex_de.Def_AlgebraicGeometry_ProperCurveProjectiveLineRationalMap
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Theorems.hex_b6.hex_eb.Thm_AlgebraicGeometry_Scheme_exists_etale_H_zero_preimage_of_filtered_coefficients

noncomputable section

section

set_option synthInstance.maxHeartbeats 240000

set_option maxHeartbeats 750000

set_option linter.style.haveILetI false

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

section
set_option autoImplicit false

namespace PhilipponCurveFiberMultiplicity

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors

universe u

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- Pulling a finite flat morphism back to an affine chart gives the
spectrum of a finite flat algebra with its original pullback square. -/
theorem exists_affine_pullback {A : Type u} [CommRing A] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Flat f] [IsFinite f] (j : Spec (.of A) ⟶ Y) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Module.Finite A B) (_ : Module.Flat A B)
      (a : Spec (.of B) ⟶ X), IsPullback a (Spec.map (CommRingCat.ofHom (algebraMap A B))) f j := by
  let T := pullback f j
  let c : T ⟶ Spec (.of A) := pullback.snd f j
  let : IsFinite c := inferInstanceAs (IsFinite (pullback.snd f j))
  let : Flat c := inferInstanceAs (Flat (pullback.snd f j))
  let : IsAffine T := isAffine_of_isAffineHom c
  let B := Γ(T, ⊤)
  let e : T ≅ Spec B := T.isoSpec
  let k : CommRingCat.of A ⟶ B := Spec.preimage (e.inv ≫ c)
  let : Algebra A B := k.hom.toAlgebra
  have hk : Spec.map k = e.inv ≫ c := Spec.map_preimage _
  have hfin : IsFinite (Spec.map k) := hk.symm ▸ (inferInstance : IsFinite (e.inv ≫ c))
  have hflat : Flat (Spec.map k) := hk.symm ▸ (inferInstance : Flat (e.inv ≫ c))
  refine ⟨B, inferInstance, inferInstance, (IsFinite.SpecMap_iff k).mp hfin, Flat.SpecMap_iff.mp hflat,
    e.inv ≫ pullback.fst f j, ?_⟩
  change IsPullback _ (Spec.map k) f j
  exact (IsPullback.of_hasPullback f j).of_iso' e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simpa using hk.symm) (by simp) (by simp)

/-- At a point above the vanishing of a parameter, the ramification index
is the length of the quotient by that parameter in the local ring. -/
theorem ramificationIdx_eq_order (p : Ideal A) [p.IsPrime] (q : Ideal B)
    [q.IsPrime] [q.LiesOver p] (t : A) (ht : p = Ideal.span {t}) :
    q.ramificationIdx A =
      (Ring.ord (Localization.AtPrime q) (algebraMap A (Localization.AtPrime q) t)).toNat := by
  rw [Ideal.ramificationIdx_eq p q, Ring.ord, ht, Ideal.map_span, Set.image_singleton]

/-- Points in a finite fiber with algebraically closed residue field have
inertia degree one. -/
theorem inertiaDeg_eq_one [Module.Finite A B] (p : Ideal A) [p.IsPrime] [IsAlgClosed p.ResidueField]
    (q : Ideal B) [q.IsPrime] [q.LiesOver p] : q.inertiaDeg A = 1 := by
  let := Localization.AtPrime.algebraOfLiesOver p q
  rw [Ideal.inertiaDeg_eq p q]
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- The sum of the orders above a rational fiber of a finite flat affine
map is the rank of the finite algebra. The inertia degrees at its points
are explicitly required to be one. -/
theorem sum_orders_eq_finrank [IsDomain A] [Module.Finite A B] [Module.Flat A B]
    (p : Ideal A) [p.IsPrime] [Fintype (p.primesOver B)] (t : A) (ht : p = Ideal.span {t})
    (hresidue : ∀ q : p.primesOver B, q.val.inertiaDeg A = 1) :
    ∑ q : p.primesOver B,
      (Ring.ord (Localization.AtPrime q.val) (algebraMap A (Localization.AtPrime q.val) t)).toNat =
      Module.finrank A B := by
  rw [← Ideal.sum_ramification_inertia_eq_finrank p B]
  apply Finset.sum_congr rfl
  intro q _
  rw [hresidue q, mul_one, ramificationIdx_eq_order p q.val t ht]

/-- The same sum computes the rank of the original finite flat scheme
morphism when the finite algebra presents its pullback to an affine chart. -/
theorem sum_orders_eq_morphism_finrank {A B : Type u} [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Flat A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [IsFinite f] (j : Spec (.of A) ⟶ Y)
    (a : Spec (.of B) ⟶ X)
    (h : IsPullback a (Spec.map (CommRingCat.ofHom (algebraMap A B))) f j)
    (p : Ideal A) [hp : p.IsPrime] [Fintype (p.primesOver B)] (t : A) (ht : p = Ideal.span {t})
    (hresidue : ∀ q : p.primesOver B, q.val.inertiaDeg A = 1) :
    ∑ q : p.primesOver B,
      (Ring.ord (Localization.AtPrime q.val) (algebraMap A (Localization.AtPrime q.val) t)).toNat =
      f.finrank (j ⟨p, hp⟩) := by
  let y : PrimeSpectrum A := ⟨p, hp⟩
  let b := Spec.map (CommRingCat.ofHom (algebraMap A B))
  rw [sum_orders_eq_finrank p t ht hresidue]
  calc
    Module.finrank A B = Module.rankAtStalk B y := by
      rw [show Module.rankAtStalk B y = Module.finrank p.ResidueField (p.Fiber B) from
        (Ideal.finrank_fiber_eq_rankAtStalk p).symm, Ideal.finrank_fiber_eq_finrank]
    _ = b.finrank y := (Scheme.Hom.finrank_SpecMap_algebraMap A B y).symm
    _ = _ := Scheme.Hom.finrank_of_isPullback a b f j h y

/-- The order on the fraction field agrees with the length of the local
quotient for a nonzero element of the valuation ring. -/
theorem log_ordFrac_eq_order {R L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    {t : R} (ht : t ≠ 0) :
    WithZero.log (Ring.ordFrac R (algebraMap R L t)) = (Ring.ord R t).toNat := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ht))
  rw [Ring.ordFrac_eq_ord R ht,
    Ring.ordMonoidWithZeroHom_eq_coe _ (mem_nonZeroDivisors_of_ne_zero ht) hn.symm, ← hn]
  rw [ENat.toNat_natCast]
  exact WithZero.log_exp (n : ℤ)

/-- Transporting a local ring and a parameter through a ring isomorphism
preserves the length of the quotient by that parameter. -/
theorem order_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (t : R) : Ring.ord R t = Ring.ord S (e t) := by
  let I : Ideal R := Ideal.span {t}
  let J : Ideal S := Ideal.span {e t}
  have h : J = I.map e.toRingHom := by simp [I, J, Ideal.map_span]
  let E := Ideal.quotientEquiv I J e h
  let : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let l : (R ⧸ I) →ₛₗ[e.toRingHom] (S ⧸ J) :=
    { toAddHom := E.toAddMonoidHom
      map_smul' := fun r x => by
        change E (Ideal.Quotient.mk I r * x) = Ideal.Quotient.mk J (e r) * E x
        rw [map_mul]
        rfl }
  change Module.length R (R ⧸ I) = Module.length S (S ⧸ J)
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective l E.bijective)]

private theorem affine_stalk_element_at_generic {X : Scheme.{u}} [IsIntegral X]
    {B : Type u} [CommRing B] (a : Spec (.of B) ⟶ X) [IsOpenImmersion a]
    (m : B →+* X.functionField) (hm : Spec.map (CommRingCat.ofHom m) ≫ a =
      X.fromSpecStalk (genericPoint X)) (q : (Spec (.of B))) (t : B) :
    algebraMap (X.presheaf.stalk (a q)) X.functionField
      ((inv (a.stalkMap q)) (StructureSheaf.toStalk (CommRingCat.of B) q t)) = m t := by
  let c := X.presheaf.stalkSpecializes (genericPoint_specializes (a q))
  let d := inv (a.stalkMap q)
  let b : CommRingCat.of B ⟶ (Spec (.of B)).presheaf.stalk q := StructureSheaf.toStalk B q
  have hb : Spec.map b = (Spec (.of B)).fromSpecStalk q := (Spec.fromSpecStalk_eq' _ _).symm
  have hl : Spec.map d ≫ (Spec (.of B)).fromSpecStalk q ≫ a = X.fromSpecStalk (a q) := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk a (x := q), ← Spec.map_comp_assoc]
    simp [d]
  have he : Spec.map (b ≫ d ≫ c) = Spec.map (CommRingCat.ofHom m) := by
    apply (cancel_mono a).mp
    simp only [Spec.map_comp, Category.assoc]
    rw [hm, hb, hl]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes (a q))
  exact congrArg (fun k : CommRingCat.of B ⟶ X.functionField => k t) (Spec.map_injective he)

/-- If a rational function is represented on an open affine chart, its
order at a codimension-one point is the order in the affine localization. -/
theorem scheme_order_eq_affine_order {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    {B : Type u} [CommRing B] (a : Spec (.of B) ⟶ X) [IsOpenImmersion a]
    (m : B →+* X.functionField) (hm : Spec.map (CommRingCat.ofHom m) ≫ a =
      X.fromSpecStalk (genericPoint X)) (q : (Spec (.of B))) (hc : Order.coheight (a q) = 1)
    [IsDiscreteValuationRing (X.presheaf.stalk (a q))] (t : B) (ht : m t ≠ 0) :
    let p : PrimeSpectrum B := q
    X.ord (m t) (a q) = (Ring.ord (Localization.AtPrime p.asIdeal)
      (algebraMap B (Localization.AtPrime p.asIdeal) t)).toNat := by
  let d := (asIso (a.stalkMap q)).commRingCatIsoToRingEquiv
  let b : CommRingCat.of B ⟶ (Spec (.of B)).presheaf.stalk q := StructureSheaf.toStalk B q
  have he : algebraMap (X.presheaf.stalk (a q)) X.functionField (d.symm (b t)) = m t :=
    affine_stalk_element_at_generic a m hm q t
  rw [X.ord_eq_unzero_ordHom hc ht, WithZero.toAdd_unzero_eq_log]
  change WithZero.log (Ring.ordFrac (X.presheaf.stalk (a q)) (m t)) = _
  rw [← he, log_ordFrac_eq_order (fun hz => ht (he.symm.trans (by rw [hz, map_zero]))),
    order_ringEquiv d, RingEquiv.apply_symm_apply]
  let : Algebra B ((structurePresheafInCommRingCat B).stalk q) :=
    (StructureSheaf.toStalk B q).hom.toAlgebra
  let e := StructureSheaf.stalkIso B q
  have h := (order_ringEquiv e.toRingEquiv
    (algebraMap B (Localization.AtPrime (show PrimeSpectrum B from q).asIdeal) t)).symm
  rw [show e.toRingEquiv (algebraMap B _ t) = b t from e.commutes t] at h
  exact congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) h

/-- An affine base change computes the local order of the generic
pullback of a coordinate. -/
theorem scheme_order_eq_chart_order {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ Y)
    (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j] (a : Spec (.of B) ⟶ X)
    (h : IsPullback a (Spec.map (CommRingCat.ofHom (algebraMap A B))) f j)
    (ev : A →+* X.functionField)
    (he : Spec.map (CommRingCat.ofHom ev) ≫ j = X.fromSpecStalk (genericPoint X) ≫ f)
    (q : (Spec (.of B))) (hc : Order.coheight (a q) = 1)
    [IsDiscreteValuationRing (X.presheaf.stalk (a q))] (t : A) (ht : ev t ≠ 0) :
    let p : PrimeSpectrum B := q
    X.ord (ev t) (a q) = (Ring.ord (Localization.AtPrime p.asIdeal)
      (algebraMap A (Localization.AtPrime p.asIdeal) t)).toNat := by
  let : IsOpenImmersion a := MorphismProperty.of_isPullback h.flip inferInstance
  let g := h.lift (X.fromSpecStalk (genericPoint X)) (Spec.map (CommRingCat.ofHom ev)) he.symm
  let m := (Spec.preimage g).hom
  have hm : Spec.map (CommRingCat.ofHom m) ≫ a = X.fromSpecStalk (genericPoint X) := by
    change Spec.map (Spec.preimage g) ≫ a = _
    rw [Spec.map_preimage]
    exact h.lift_fst _ _ _
  have hg : CommRingCat.ofHom (algebraMap A B) ≫ Spec.preimage g = CommRingCat.ofHom ev := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact h.lift_snd _ _ _
  have hmt : m (algebraMap A B t) = ev t := congrArg (fun k : CommRingCat.of A ⟶ X.functionField => k t) hg
  simpa only [hmt, ← IsScalarTower.algebraMap_apply] using
    scheme_order_eq_affine_order a m hm q hc (algebraMap A B t) (hmt.symm ▸ ht)

/-- A chart coordinate has zero order at points of the chart away from
its vanishing fiber. -/
theorem scheme_order_eq_zero_off_fiber {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ Y)
    (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j] (a : Spec (.of B) ⟶ X)
    (h : IsPullback a (Spec.map (CommRingCat.ofHom (algebraMap A B))) f j)
    (ev : A →+* X.functionField)
    (he : Spec.map (CommRingCat.ofHom ev) ≫ j = X.fromSpecStalk (genericPoint X) ≫ f)
    (p : Ideal A) [hp : p.IsMaximal] (t : A) (ht : p = Ideal.span {t}) (hn : ev t ≠ 0)
    {x : X} (hx : f x ∈ Set.range j) (hnot : f x ≠ j ⟨p, hp.isPrime⟩)
    (hc : Order.coheight x = 1) [IsDiscreteValuationRing (X.presheaf.stalk x)] : X.ord (ev t) x = 0 := by
  obtain ⟨w, hw⟩ := hx
  obtain ⟨q, hq, hb⟩ := Scheme.exists_preimage_of_isPullback h x w hw.symm
  have hne : w ≠ ⟨p, hp.isPrime⟩ := fun hw' => hnot (hw.symm.trans (congrArg (fun y => j y) hw'))
  let q' : PrimeSpectrum B := q
  let w' : PrimeSpectrum A := w
  have hcomap : q'.asIdeal.comap (algebraMap A B) = w'.asIdeal :=
    congrArg (fun z : (Spec (.of A)) => (show PrimeSpectrum A from z).asIdeal) hb
  have htq : algebraMap A B t ∉ q'.asIdeal := by
    intro htq
    have htw : t ∈ w'.asIdeal := hcomap ▸ htq
    have hle : p ≤ w'.asIdeal := ht.symm ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr htw)
    exact hne (PrimeSpectrum.ext (hp.eq_of_le w'.isPrime.ne_top hle).symm)
  subst x
  rw [scheme_order_eq_chart_order f j a h ev he q hc t hn]
  have hu : IsUnit (algebraMap A (Localization.AtPrime q'.asIdeal) t) := by
    rw [IsScalarTower.algebraMap_apply A B]
    exact IsLocalization.map_units (Localization.AtPrime q'.asIdeal)
      (⟨algebraMap A B t, htq⟩ : q'.asIdeal.primeCompl)
  rw [Ring.ord_of_isUnit hu]
  simp

/-- Primes above a point of an affine chart are exactly the points in the
corresponding fiber of the original morphism. -/
noncomputable def primesOverEquivFiber {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) {j : Spec (.of A) ⟶ Y} [IsOpenImmersion j]
    {a : Spec (.of B) ⟶ X}
    (h : IsPullback a (Spec.map (CommRingCat.ofHom (algebraMap A B))) f j)
    (p : Ideal A) [hp : p.IsPrime] : p.primesOver B ≃ {x : X // f x = j ⟨p, hp⟩} := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let y : (Spec (.of A)) := ⟨p, hp⟩
  let : IsOpenImmersion a := MorphismProperty.of_isPullback h.flip inferInstance
  let P (q : p.primesOver B) : (Spec (.of B)) := ⟨q.val, inferInstance⟩
  have hP (q : p.primesOver B) : b (P q) = y := by
    change PrimeSpectrum.comap (algebraMap A B) (P q) = (show PrimeSpectrum A from y)
    exact PrimeSpectrum.ext (Ideal.over_def q.val p).symm
  have hsq (q : (Spec (.of B))) : f (a q) = j (b q) :=
    congrArg (fun k : Spec (.of B) ⟶ Y => k q) h.w
  refine Equiv.ofBijective (fun q => ⟨a (P q), (hsq _).trans (congrArg (fun z => j z) (hP q))⟩)
    ⟨?_, ?_⟩
  · intro q q' heq
    have he : P q = P q' := a.isOpenEmbedding.injective (congrArg Subtype.val heq)
    exact Subtype.ext (congrArg (fun z : (Spec (.of B)) => (show PrimeSpectrum B from z).asIdeal) he)
  · intro x
    obtain ⟨z, hz, hz'⟩ := Scheme.exists_preimage_of_isPullback h x.val y x.property
    let q : PrimeSpectrum B := z
    have hq : q.asIdeal.LiesOver p := by
      constructor
      exact (congrArg (fun z : (Spec (.of A)) => (show PrimeSpectrum A from z).asIdeal) hz').symm
    refine ⟨⟨q.asIdeal, q.isPrime, hq⟩, Subtype.ext hz⟩

/-- The sum of the orders at the points in a rational fiber is the rank
of the finite flat map. The coordinate generates the ideal of the fiber. -/
theorem sum_scheme_orders_eq_rank {A B : Type u} [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Flat A B]
    {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ Y) [Flat f] [IsFinite f]
    (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j] (a : Spec (.of B) ⟶ X)
    (h : IsPullback a (Spec.map (CommRingCat.ofHom (algebraMap A B))) f j)
    (p : Ideal A) [hp : p.IsPrime] [IsAlgClosed p.ResidueField]
    [Fintype {x : X // f x = j ⟨p, hp⟩}]
    (hcodim : ∀ x : X, f x = j ⟨p, hp⟩ → Order.coheight x = 1)
    (hreg : ∀ x : X, f x = j ⟨p, hp⟩ → IsDiscreteValuationRing (X.presheaf.stalk x))
    (ev : A →+* X.functionField)
    (he : Spec.map (CommRingCat.ofHom ev) ≫ j = X.fromSpecStalk (genericPoint X) ≫ f)
    (t : A) (ht : p = Ideal.span {t}) (hn : ev t ≠ 0) :
    ∑ x : {x : X // f x = j ⟨p, hp⟩}, X.ord (ev t) x.val = (f.finrank (j ⟨p, hp⟩) : ℤ) := by
  let e := primesOverEquivFiber f h p
  have hfinite : (p.primesOver B).Finite := Algebra.QuasiFinite.finite_primesOver p
  let : Fintype (p.primesOver B) := hfinite.fintype
  calc
    _ = ∑ q : p.primesOver B, X.ord (ev t) (e q).val :=
      (e.sum_comp (fun x => X.ord (ev t) x.val)).symm
    _ = ∑ q : p.primesOver B,
          ((Ring.ord (Localization.AtPrime q.val) (algebraMap A (Localization.AtPrime q.val) t)).toNat : ℤ) := by
      apply Finset.sum_congr rfl
      intro q _
      let Q : (Spec (.of B)) := ⟨q.val, inferInstance⟩
      have hQ : f (a Q) = j ⟨p, hp⟩ := (e q).property
      let : IsDiscreteValuationRing (X.presheaf.stalk (a Q)) := hreg _ hQ
      exact scheme_order_eq_chart_order f j a h ev he Q (hcodim _ hQ) t hn
    _ = _ := by
      exact_mod_cast sum_orders_eq_morphism_finrank f j a h p t ht
        (fun q => inertiaDeg_eq_one p q.val)

end PhilipponCurveFiberMultiplicity
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory TopologicalSpace
open PhilipponProjectiveLineCharts (grading embedding)
open PhilipponCurveToProjectiveLine (projectiveLine)
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace PhilipponPrincipalDivisorDegree

universe u
variable (K : Type u) [Field K]

private abbrev A := MvPolynomial (Fin 1) K
private abbrev parameter : A K := MvPolynomial.X 0
private abbrev zeroEval : A K →+* K := (MvPolynomial.aeval (fun _ : Fin 1 => (0 : K))).toRingHom
private abbrev zeroIdeal := RingHom.ker (zeroEval K)

private theorem zeroEval_surjective : Function.Surjective (zeroEval K) := by
  intro c
  exact ⟨MvPolynomial.C c, MvPolynomial.aeval_C _ c⟩

private instance : (zeroIdeal K).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (zeroEval K) (zeroEval_surjective K)

private theorem zeroIdeal_eq_span : zeroIdeal K = Ideal.span {parameter K} := by
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  have he : zeroEval K = Polynomial.constantCoeff.comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [zeroEval, e]
    · intro n
      fin_cases n
      simp [zeroEval, e, MvPolynomial.uniqueAlgEquiv]
  have hp : zeroIdeal K = (RingHom.ker Polynomial.constantCoeff).comap e.toRingHom := by
    rw [zeroIdeal, he]
    rfl
  have hX : e (parameter K) = Polynomial.X := by simp [e, MvPolynomial.uniqueAlgEquiv]
  have hm : (zeroIdeal K).map e.toRingHom = (Ideal.span {parameter K}).map e.toRingHom := by
    rw [hp, Ideal.map_comap_of_surjective e.toRingHom e.surjective, Polynomial.ker_constantCoeff,
      Ideal.map_span, Set.image_singleton]
    exact congrArg (fun t : Polynomial K => Ideal.span {t}) hX.symm
  apply Ideal.comap_injective_of_surjective e.symm.toRingHom e.symm.surjective
  exact (Ideal.map_comap_of_equiv e.toRingEquiv).symm.trans
    (hm.trans (Ideal.map_comap_of_equiv e.toRingEquiv))

private instance [IsAlgClosed K] : IsAlgClosed (zeroIdeal K).ResidueField := by
  let p := zeroIdeal K
  let d : p.ResidueField →+* K := Ideal.ResidueField.lift p (zeroEval K) le_rfl (by
    intro r hr
    exact isUnit_iff_ne_zero.mpr hr)
  have hd : Function.Surjective d := by
    intro c
    obtain ⟨b, hb⟩ := zeroEval_surjective K c
    refine ⟨algebraMap (A K) p.ResidueField b, ?_⟩
    exact (Ideal.ResidueField.lift_algebraMap ..).trans hb
  exact IsAlgClosed.of_ringEquiv K p.ResidueField (RingEquiv.ofBijective d ⟨d.injective, hd⟩).symm

private abbrev origin : (Spec (.of (A K))) := ⟨zeroIdeal K, inferInstance⟩

private theorem embedding_range (i : Fin 2) : Set.range (embedding K i) =
    (Proj.basicOpen (grading K) (MvPolynomial.X i) : Set (projectiveLine K)) := by
  let e := Spec.map (CommRingCat.ofHom
    (PhilipponProjectiveLineCharts.equiv K i).toRingEquiv.toRingHom)
  let : IsIso (CommRingCat.ofHom (PhilipponProjectiveLineCharts.equiv K i).toRingEquiv.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (PhilipponProjectiveLineCharts.equiv K i).bijective
  let : IsIso e := inferInstanceAs (IsIso (Spec.map _))
  rw [range_eq_range_of_surjective (embedding K i)
    (Proj.awayι (grading K) _ (ProjSpace.X_mem_one K 1 i) one_pos) e rfl,
    ← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]

private theorem embedding_cover (x : projectiveLine K) :
    x ∈ Set.range (embedding K 0) ∨ x ∈ Set.range (embedding K 1) := by
  have h : x ∈ ⨆ i : Fin 2, Proj.basicOpen (grading K) (MvPolynomial.X i) := by
    rw [Proj.iSup_basicOpen_eq_top _ _ (ProjSpace.irrelevant_le_span_X K 1)]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
  have hi' : x ∈ Set.range (embedding K i) := (embedding_range K i).symm ▸ hi
  fin_cases i
  · exact Or.inl hi'
  · exact Or.inr hi'

private theorem embedding_origin_closed (i : Fin 2) :
    IsClosed ({embedding K i (origin K)} : Set (projectiveLine K)) := by
  let : JacobsonSpace (projectiveLine K) := LocallyOfFiniteType.jacobsonSpace (ProjSpace.π K 1)
  exact (embedding K i).closePoints_subset_preimage_closedPoints
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal (show PrimeSpectrum (A K) from origin K)).mpr inferInstance)

private theorem embedding_origins_ne : embedding K 0 (origin K) ≠ embedding K 1 (origin K) := by
  let f (i : Fin 2) := PhilipponProjectiveLinePoints.point (RingHom.id K) i (0 : K)
  let x : (Spec (.of K)) := IsLocalRing.closedPoint K
  have he (i : Fin 2) : embedding K i (origin K) = f i x := by
    have hzero : (Spec.map (CommRingCat.ofHom (zeroEval K))) x = origin K := by
      apply PrimeSpectrum.ext
      change (IsLocalRing.closedPoint K).asIdeal.comap (zeroEval K) = zeroIdeal K
      rw [(IsSimpleOrder.eq_bot_or_eq_top (IsLocalRing.closedPoint K).asIdeal).resolve_right
        (IsLocalRing.closedPoint K).isPrime.ne_top]
      exact (RingHom.ker_eq_comap_bot (zeroEval K)).symm
    rw [← hzero, ← Scheme.Hom.comp_apply, PhilipponCurveToProjectiveLine.coordinate_point]
    rfl
  rw [he 0, he 1]
  let U := Proj.basicOpen (grading K) (MvPolynomial.X 0)
  have h0 : f 0 x ∈ U := by
    change x ∈ f 0 ⁻¹ᵁ U
    dsimp only [f, U]
    rw [PhilipponProjectiveLinePoints.point_preimage_basicOpen]
    simp
  have h1 : f 1 x ∉ U := by
    change x ∉ f 1 ⁻¹ᵁ U
    dsimp only [f, U]
    rw [PhilipponProjectiveLinePoints.point_preimage_basicOpen]
    simp
  exact fun h => h1 (h ▸ h0)

private theorem isClosed_singleton_of_finite_fiber {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    {x : X} {y : Y} (h : f x = y) (hy : IsClosed ({y} : Set Y)) : IsClosed ({x} : Set X) := by
  apply closure_eq_iff_isClosed.mp
  refine Set.Subset.antisymm (fun z hz => ?_) subset_closure
  have hs : x ⤳ z := specializes_iff_mem_closure.mpr hz
  have hfz : f z = y := (hs.map f.continuous).mem_closed hy h
  exact Set.mem_singleton_iff.mpr ((f.isDiscrete_preimage_singleton y).eq_of_specializes hs h hfz).symm

private theorem order_inv {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    {z : X.functionField} (hz : z ≠ 0) (x : X) : X.ord z⁻¹ x = -X.ord z x := by
  have h1 := X.ord_mul (x := x) (f := 1) (g := 1) one_ne_zero one_ne_zero
  rw [one_mul] at h1
  have h := X.ord_mul (x := x) hz (inv_ne_zero hz)
  rw [mul_inv_cancel₀ hz] at h
  linarith

/-- Every principal divisor on a smooth proper integral curve over an
algebraically closed field has degree zero. -/
theorem sum_principalDivisor_eq_zero [IsAlgClosed K] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [NoetherianSpace X]
    (r : X ⟶ Spec (.of K)) [IsProper r] [Smooth r] (hX : topologicalKrullDim X = 1)
    (g : Additive X.functionFieldˣ) :
    (PhilipponCurvePrincipalDivisor.principalDivisor X hX.le g).sum (fun _ n => n) = 0 := by
  classical
  let d := PhilipponCurvePrincipalDivisor.principalDivisor X hX.le g
  let z : X.functionField := g.toMul
  have hz : z ≠ 0 := g.toMul.ne_zero
  have hd (x : closedPoints X) : d x = X.ord z x.val := rfl
  let : Algebra K X.functionField := (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ r)).hom.toAlgebra
  have hbase : Spec.map (CommRingCat.ofHom (algebraMap K X.functionField)) =
      X.fromSpecStalk (genericPoint X) ≫ r := Spec.map_preimage _
  by_cases ha : IsAlgebraic K z
  · have h := PhilipponCurveToProjectiveLine.order_eq_zero_of_isAlgebraic K r hbase ha
    have hd0 : d = 0 := by
      ext x
      rw [hd, h]
      rfl
    change d.sum (fun _ n => n) = 0
    rw [hd0, Finsupp.sum_zero_index]
  obtain ⟨f, _hf, he0, he1, hfin, hflat⟩ :=
    PhilipponCurveToProjectiveLine.exists_finite_flat_morphism K r hX.le hbase z ha
  let y (i : Fin 2) : projectiveLine K := embedding K i (origin K)
  let Fib (i : Fin 2) := {x : X // f x = y i}
  let (i : Fin 2) : Fintype (Fib i) := (f.finite_preimage_singleton (y i)).fintype
  have hc (i : Fin 2) (x : Fib i) : IsClosed ({x.val} : Set X) :=
    isClosed_singleton_of_finite_fiber f x.property (embedding_origin_closed K i)
  have hreg (x : closedPoints X) : Order.coheight x.val = 1 ∧
      IsDiscreteValuationRing (X.presheaf.stalk x.val) :=
    PhilipponCurvePrincipalDivisor.coheight_and_dvr_of_closed hX x.val x.property
      (PhilipponSmoothSchemeRegular.stalk K r x.val)
  let eval (w : X.functionField) : A K →+* X.functionField :=
    (MvPolynomial.aeval (fun _ : Fin 1 => w)).toRingHom
  have hchart (i : Fin 2) (w : X.functionField) (hn : w ≠ 0)
      (he : Spec.map (CommRingCat.ofHom (eval w)) ≫ embedding K i =
        X.fromSpecStalk (genericPoint X) ≫ f) :
      (∑ x : Fib i, X.ord w x.val) = f.finrank (y i) ∧
      ∀ x : closedPoints X, f x.val ∈ Set.range (embedding K i) →
        f x.val ≠ y i → X.ord w x.val = 0 := by
    obtain ⟨B, _, _, _, _, a, h⟩ :=
      PhilipponCurveFiberMultiplicity.exists_affine_pullback f (embedding K i)
    have hEval : eval w (parameter K) = w := MvPolynomial.aeval_X _ _
    have hne : eval w (parameter K) ≠ 0 := hEval.symm ▸ hn
    constructor
    · have hsum := PhilipponCurveFiberMultiplicity.sum_scheme_orders_eq_rank f (embedding K i) a h
        (zeroIdeal K) (fun x hx => (hreg ⟨x, hc i ⟨x, hx⟩⟩).1)
        (fun x hx => (hreg ⟨x, hc i ⟨x, hx⟩⟩).2)
        (eval w) he (parameter K) (zeroIdeal_eq_span K) hne
      simpa only [hEval] using hsum
    · intro x hx hny
      let : IsDiscreteValuationRing (X.presheaf.stalk x.val) := (hreg x).2
      have hzero := PhilipponCurveFiberMultiplicity.scheme_order_eq_zero_off_fiber
        f (embedding K i) a h (eval w) he (zeroIdeal K) (parameter K) (zeroIdeal_eq_span K)
        hne hx hny (hreg x).1
      simpa only [hEval] using hzero
  obtain ⟨hs0, hv0⟩ := hchart 0 z hz he0.symm
  obtain ⟨hs1, hv1⟩ := hchart 1 z⁻¹ (inv_ne_zero hz) he1.symm
  let e (i : Fin 2) : Fib i ↪ closedPoints X :=
    ⟨fun x => ⟨x.val, hc i x⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun x : closedPoints X => x.val) h)⟩
  let S (i : Fin 2) : Finset (closedPoints X) := Finset.univ.map (e i)
  have hS (i : Fin 2) (x : closedPoints X) : x ∈ S i ↔ f x.val = y i := by
    constructor
    · intro hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
      exact v.property
    · intro hx
      exact Finset.mem_map.mpr ⟨⟨x.val, hx⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  have hdis : Disjoint (S 0) (S 1) := Finset.disjoint_left.mpr fun x hx0 hx1 =>
    embedding_origins_ne K (((hS 0 x).mp hx0).symm.trans ((hS 1 x).mp hx1))
  have hsupport : d.support ⊆ S 0 ∪ S 1 := by
    intro x hx
    by_contra hm
    have hn0 : f x.val ≠ y 0 := fun h => hm (Finset.mem_union.mpr (Or.inl ((hS 0 x).mpr h)))
    have hn1 : f x.val ≠ y 1 := fun h => hm (Finset.mem_union.mpr (Or.inr ((hS 1 x).mpr h)))
    apply (Finsupp.mem_support_iff.mp hx)
    rw [hd]
    rcases embedding_cover K (f x.val) with h | h
    · exact hv0 x h hn0
    · have hzero := hv1 x h hn1
      rw [order_inv hz] at hzero
      exact neg_eq_zero.mp hzero
  let : IsIntegral (projectiveLine K) := PhilipponAlterationProjection.projective_space_integral K 1
  let : IsLocallyNoetherian (projectiveLine K) := LocallyOfFiniteType.isLocallyNoetherian (ProjSpace.π K 1)
  let : LocallyOfFinitePresentation f := inferInstance
  have hrank := f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace (y 0) (y 1)
  change (∑ x ∈ d.support, d x) = 0
  calc
    _ = ∑ x ∈ S 0 ∪ S 1, d x :=
      Finset.sum_subset hsupport fun x _ hx => Finsupp.notMem_support_iff.mp hx
    _ = (∑ x ∈ S 0, d x) + (∑ x ∈ S 1, d x) := Finset.sum_union hdis
    _ = (∑ x : Fib 0, X.ord z x.val) - (∑ x : Fib 1, X.ord z⁻¹ x.val) := by
      simp only [S, Finset.sum_map, hd]
      have hn (x : Fib 1) : X.ord z x.val = -(X.ord z⁻¹ x.val) := by rw [order_inv hz, neg_neg]
      simp only [e, Function.Embedding.coeFn_mk, hn, Finset.sum_neg_distrib, sub_eq_add_neg]
    _ = 0 := by rw [hs0, hs1, hrank, sub_self]

end PhilipponPrincipalDivisorDegree
end

end


end


