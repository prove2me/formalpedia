-- Prove2me | Definitions.hex_1b.hex_fc.Def_AlgebraicGeometry_EtaleDivisorSequenceScalarExtension
-- name    : AlgebraicGeometry_EtaleDivisorSequenceScalarExtension
-- status  : Definition
-- author  : @tomasz
-- created : 2026-12-02T23:34:40.077791+00:00
-- url     : https://prove2.me/theorems/1bfce351-a0a5-58aa-ad22-0fe34678b3e2
-- title:
--   Scalar extension of the étale divisor sequence
-- statement:
--   Pullback of regular units, rational units, and divisors gives a morphism of divisor sequences. Its divisor component pulls back the closed-point coefficients.
-- source:
--   Stacks Project, Theorem 59.68.1 and Section 33.44, https://stacks.math.columbia.edu/tag/03RH.

import Definitions.hex_d0.hex_3d.Def_AlgebraicGeometry_EtaleCohomologyRestrictionComposition
import Definitions.hex_8a.hex_e5.Def_AlgebraicGeometry_EtaleDivisorClassesDegree
import Definitions.hex_58.hex_f3.Def_AlgebraicGeometry_EtaleDivisorSequence
import Definitions.hex_7a.hex_83.Def_AlgebraicGeometry_EtaleFieldUnitsGalois
import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Definitions.hex_45.hex_56.Def_AlgebraicGeometry_EtaleTwoAffineFilteredCohomology
import Definitions.hex_6c.hex_1b.Def_AlgebraicGeometry_PrincipalDivisorScalarExtension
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
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open PhilipponEtaleAcyclicCohomology (globalSections globalSectionsIso globalSectionsIso_hom_app_eq_map
  isTerminal pullbackConstantIso terminalComparison)
open PhilipponEtaleBaseChangeComparison (baseChange)
open PhilipponEtaleClosedPushforward (pushforward)
open PhilipponEtalePullbackResolution (restrictGlobalSections)
open PhilipponEtalePullbackComposition
  (pullbackCompIso restrictGlobalSections_app_eq restrictGlobalSections_comp)
open PhilipponEtaleSmallSite (pullbackAdjunction pullbackSheaves)
open PhilipponEtalePrimeTorsionComparison (restrict)

noncomputable section

namespace PhilipponEtaleCohomologyRestrictionComp

universe u

private abbrev Ab (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}
/-- In degree zero, restriction followed by a coefficient map is the map
on global sections induced by its adjoint. -/
theorem sectionsEquiv_restrict_along {X Y : Scheme.{u}} (f : Y ⟶ X)
    {F : Ab X} {G : Ab Y} (c : F ⟶ (pushforward f).obj G) (x : F.H 0) :
    sectionsEquiv G (Sheaf.H.map (((pullbackAdjunction f).homEquiv F G).symm c) 0
      (restrict f F 0 x)) =
      (((globalSections X).map c) ≫ (globalSectionsIso f).hom.app G) (sectionsEquiv F x) := by
  let e := pullbackAdjunction f
  let m := (e.homEquiv F G).symm c
  have hm : e.unit.app F ≫ (pushforward f).map m = c :=
    (e.homEquiv_unit F G m).symm.trans ((e.homEquiv F G).apply_symm_apply c)
  change sectionsEquiv G (Sheaf.H.map m 0 (restrict f F 0 x)) = _
  rw [← Sheaf.H.equiv₀_naturality, sectionsEquiv_restrict f F x, restrictGlobalSections_app_eq]
  have h := (globalSectionsIso f).hom.naturality m
  change ((globalSections X).map ((pullbackAdjunction f).unit.app F) ≫
      (globalSectionsIso f).hom.app ((pullbackSheaves f).obj F) ≫
      (globalSections Y).map m) (sectionsEquiv F x) = _
  rw [← h, Functor.comp_map, ← Functor.map_comp_assoc, hm]
  rfl

/-- Restricting the pulled-back global section to a base-changed chart is
the chart component of the adjoint coefficient map. -/
theorem sectionsEquiv_restrict_along_chart {X Y : Scheme.{u}} (f : Y ⟶ X)
    {F : Ab X} {G : Ab Y} (c : F ⟶ (pushforward f).obj G) (x : F.H 0) (U : X.Etale) :
    G.obj.map ((isTerminal Y).from ((baseChange f).obj U)).op
      (sectionsEquiv G (Sheaf.H.map (((pullbackAdjunction f).homEquiv F G).symm c) 0 (restrict f F 0 x))) =
    c.hom.app (op U) (F.obj.map ((isTerminal X).from U).op (sectionsEquiv F x)) := by
  let k := (isTerminal X).from U
  let l := (isTerminal Y).from ((baseChange f).obj U)
  let t := (terminalComparison f).inv
  have ht := (isTerminal Y).ofIso (terminalComparison f).symm
  have hk : l ≫ t = (baseChange f).map k := ht.hom_ext _ _
  rw [sectionsEquiv_restrict_along, globalSectionsIso_hom_app_eq_map f G t]
  change G.obj.map l.op (G.obj.map t.op (c.hom.app (op (Scheme.Etale.mk (𝟙 X))) (sectionsEquiv F x))) = _
  rw [← ConcreteCategory.comp_apply, ← G.obj.map_comp]
  change G.obj.map (l ≫ t).op _ = _
  rw [hk]
  exact (NatTrans.naturality_apply c.hom k.op (sectionsEquiv F x)).symm

end PhilipponEtaleCohomologyRestrictionComp
end

end


section
set_option autoImplicit false

open scoped TensorProduct

namespace PhilipponTensorProductOverAlgClosed

noncomputable section

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

private theorem repr_map_left {I A D : Type*}
    [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    (b : Module.Basis I k B) (f : A →ₐ[k] D) (x : A ⊗[k] B) (i : I) :
    (b.baseChange D).repr (Algebra.TensorProduct.map f (AlgHom.id k B) x) i =
      f ((b.baseChange A).repr x i) := by
  induction x with
  | zero => simp
  | tmul a y =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Module.Basis.baseChange_repr_tmul,
      Algebra.smul_def, map_mul, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- A nonzero finite-type algebra over an algebraically closed field has a rational point. -/
theorem exists_specialization [IsAlgClosed k] (D : Type*) [CommRing D] [Nontrivial D]
    [Algebra k D] [Algebra.FiniteType k D] : Nonempty (D →ₐ[k] k) := by
  obtain ⟨m, hm, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal D) bot_ne_top
  let : m.IsMaximal := hm
  let : Field (D ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite k (D ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (D ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId k (D ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

/-- Over an algebraically closed field, the tensor product of a field extension
with any domain algebra is a domain. -/
theorem isDomain_tensorProduct [IsAlgClosed k] [IsDomain B]
    (A : Type*) [Field A] [Algebra k A] : IsDomain (A ⊗[k] B) := by
  classical
  have hn := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k A B
    (RingHom.injective _) (RingHom.injective _)
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩, hn⟩
  intro x y hxy
  by_contra h
  push Not at h
  let I := Module.Free.ChooseBasisIndex k B
  let b : Module.Basis I k B := Module.Free.chooseBasis k B
  let fx := (b.baseChange A).repr x
  let fy := (b.baseChange A).repr y
  have nonzero_index {z : A ⊗[k] B} (hz : z ≠ 0) :
      ∃ i : I, (b.baseChange A).repr z i ≠ 0 := by
    by_contra h'
    push Not at h'
    apply hz ((b.baseChange A).repr.injective ?_)
    ext i
    simpa only [map_zero, Finsupp.zero_apply] using h' i
  obtain ⟨i, hi⟩ := nonzero_index h.1
  obtain ⟨j, hj⟩ := nonzero_index h.2
  let s : Finset A := (fx.support.image fx ∪ fy.support.image fy) ∪ {(fx i)⁻¹, (fy j)⁻¹}
  let R := Algebra.adjoin k (s : Set A)
  let : Algebra.FiniteType k R := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  have hmem (g : I →₀ A) (hg : g.support.image g ⊆ s) (a : I) : g a ∈ R := by
    by_cases ha : a ∈ g.support
    · exact Algebra.subset_adjoin (hg (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
    · simpa only [Finsupp.notMem_support_iff.mp ha] using R.zero_mem
  have hxs : fx.support.image fx ⊆ s := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hys : fy.support.image fy ⊆ s := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  let liftCoeffs (g : I →₀ A) (hg : g.support.image g ⊆ s) : I →₀ R :=
    Finsupp.onFinset g.support (fun a => ⟨g a, hmem g hg a⟩)
      (fun a ha => Finsupp.mem_support_iff.mpr fun ha' => ha (Subtype.ext ha'))
  let X := (b.baseChange R).repr.symm (liftCoeffs fx hxs)
  let Y := (b.baseChange R).repr.symm (liftCoeffs fy hys)
  have hX : (b.baseChange R).repr X = liftCoeffs fx hxs := (b.baseChange R).repr.apply_symm_apply _
  have hY : (b.baseChange R).repr Y = liftCoeffs fy hys := (b.baseChange R).repr.apply_symm_apply _
  let ι := Algebra.TensorProduct.map R.val (AlgHom.id k B)
  have he (z : R ⊗[k] B) (a : I) :
      (b.baseChange A).repr (ι z) a = ((b.baseChange R).repr z a : A) :=
    repr_map_left b R.val z a
  have hι : Function.Injective ι := by
    intro u v huv
    apply (b.baseChange R).repr.injective
    ext a
    exact (he u a).symm.trans ((congrArg (fun z => (b.baseChange A).repr z a) huv).trans (he v a))
  have hx : ι X = x := by
    apply (b.baseChange A).repr.injective
    ext a
    rw [he, hX]
    rfl
  have hy : ι Y = y := by
    apply (b.baseChange A).repr.injective
    ext a
    rw [he, hY]
    rfl
  have hXY : X * Y = 0 := hι (by rw [map_mul, map_zero, hx, hy, hxy])
  obtain ⟨τ⟩ := exists_specialization (k := k) R
  let ψ := Algebra.TensorProduct.map τ (AlgHom.id k B)
  have unit_specializes (a : R) (ha : (a : A) ≠ 0) (ha' : (a : A)⁻¹ ∈ R) : τ a ≠ 0 := by
    let inv : R := ⟨(a : A)⁻¹, ha'⟩
    have e : a * inv = 1 := Subtype.ext (mul_inv_cancel₀ ha)
    have hu : IsUnit a := isUnit_iff_exists_inv.mpr ⟨inv, e⟩
    exact (hu.map τ).ne_zero
  have specialize_nonzero (g : I →₀ A) (hg : g.support.image g ⊆ s)
      (z : R ⊗[k] B) (hz : (b.baseChange R).repr z = liftCoeffs g hg)
      (a : I) (ha : g a ≠ 0) (ha' : (g a)⁻¹ ∈ R) : ψ z ≠ 0 := by
    intro hzero
    have e := repr_map_left b τ z a
    rw [show Algebra.TensorProduct.map τ (AlgHom.id k B) z = 0 from hzero,
      map_zero, Finsupp.zero_apply, hz] at e
    exact unit_specializes _ ha ha' e.symm
  have hxi : (fx i)⁻¹ ∈ R :=
    Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hyj : (fy j)⁻¹ ∈ R :=
    Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))))
  let e := Algebra.TensorProduct.lid k B
  have hzero : e (ψ X) * e (ψ Y) = 0 := by
    rw [← map_mul, ← map_mul, hXY, map_zero, map_zero]
  exact mul_ne_zero
    (fun hzero => specialize_nonzero fx hxs X hX i hi hxi (e.injective (hzero.trans (map_zero e).symm)))
    (fun hzero => specialize_nonzero fy hys Y hY j hj hyj (e.injective (hzero.trans (map_zero e).symm)))
    hzero

end

end PhilipponTensorProductOverAlgClosed
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

namespace PhilipponIntegralFieldExtension

universe u

/-- An extension field of an algebraically closed field is geometrically integral. -/
theorem geometricallyIntegral_specMap {K E : Type u} [Field K] [IsAlgClosed K] [Field E]
    (φ : K →+* E) : GeometricallyIntegral (Spec.map (CommRingCat.ofHom φ)) := by
  constructor
  intro L _ z T a b h
  let : Algebra K E := φ.toAlgebra
  let ψ := (Spec.preimage z).hom
  let : Algebra K L := ψ.toAlgebra
  have hz : Spec.map (CommRingCat.ofHom (algebraMap K L)) = z := Spec.map_preimage z
  let : IsDomain (E ⊗[K] L) := PhilipponTensorProductOverAlgClosed.isDomain_tensorProduct E
  have h' : IsPullback a b (Spec.map (CommRingCat.ofHom (algebraMap K E)))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) := hz.symm ▸ h
  let e := h'.isoPullback ≪≫ pullbackSpecIso K E L
  exact IsIntegral.of_isIso e.inv

/-- Flatness makes the generic fiber dense. With geometrically integral
fibers over an integral, locally Noetherian base, the source is integral. -/
theorem isIntegral_of_flat {X Y : Scheme.{u}} (a : Y ⟶ X) [IsIntegral X]
    [IsLocallyNoetherian X] [Flat a] [GeometricallyIntegral a] : IsIntegral Y := by
  have : IsReduced Y := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian a
  let η := genericPoint X
  let j := a.fiberι η
  have hη : IsGenericPoint η Set.univ := genericPoint_spec X
  have hd : DenseRange j := by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro y
    obtain ⟨z, hzy, hz⟩ := Flat.generalizingMap a (hη.specializes (Set.mem_univ (a y)))
    have hz' : z ∈ Set.range j := (a.range_fiberι η).ge hz
    exact hzy.mem_closed isClosed_closure (subset_closure hz')
  have hir : IsIrreducible (Set.range j) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (a.fiber η)).image j j.continuous.continuousOn
  have : IrreducibleSpace Y := by
    apply (irreducibleSpace_def Y).mpr
    change IsIrreducible (Set.univ : Set Y)
    rw [← hd.closure_range]
    exact hir.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- An integral finite-type scheme over an algebraically closed field stays
integral after any field extension. -/
theorem isIntegral_of_baseChange {K E : Type u} [Field K] [IsAlgClosed K] [Field E]
    (φ : K →+* E) {X Y : Scheme.{u}} [IsIntegral X] (r : X ⟶ Spec (.of K))
    [LocallyOfFiniteType r] (s : Y ⟶ Spec (.of E)) (a : Y ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r) : IsIntegral Y := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian r
  let : GeometricallyIntegral (Spec.map (CommRingCat.ofHom φ)) := geometricallyIntegral_specMap φ
  let : GeometricallyIntegral a := MorphismProperty.of_isPullback h inferInstance
  let : Flat a := MorphismProperty.of_isPullback h
    (inferInstance : Flat (Spec.map (CommRingCat.ofHom φ)))
  exact isIntegral_of_flat a

/-- The dimension of a smooth integral scheme over an algebraically closed
field is unchanged by any field extension. -/
theorem dimension_eq_of_smooth_baseChange {K E : Type u} [Field K] [IsAlgClosed K] [Field E]
    (φ : K →+* E) {X Y : Scheme.{u}} [IsIntegral X] (r : X ⟶ Spec (.of K))
    [Smooth r] (s : Y ⟶ Spec (.of E)) (a : Y ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r) :
    topologicalKrullDim Y = topologicalKrullDim X := by
  let : IsIntegral Y := isIntegral_of_baseChange φ r s a h
  obtain ⟨n, hr⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace r
  let : SmoothOfRelativeDimension n r := hr
  let : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension n) :=
    smoothOfRelativeDimension_isStableUnderBaseChange n
  let : SmoothOfRelativeDimension n s := MorphismProperty.of_isPullback h.flip hr
  exact (PhilipponSmoothRelativeDimension.dimension_eq_of_smoothOfRelativeDimension E s n).trans
    (PhilipponSmoothRelativeDimension.dimension_eq_of_smoothOfRelativeDimension K r n).symm

end PhilipponIntegralFieldExtension
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open PhilipponClosedPointScalarExtension (pullbackDivisors pullbackDivisors_restrict pullback_principalDivisor)
open PhilipponClosedPointScalarExtension (pullbackDivisors_apply_of_closed pullbackDivisors_apply_of_not_closed)
open PhilipponCurvePrincipalDivisor (principalDivisor pullbackFunctionField pullbackFunctionField_appTop
  pullbackFunctionField_comp pullbackFunctionField_congr)
open PhilipponEtaleAffineSections (sectionsAt)
open PhilipponEtaleBaseChangeComparison (baseChange map_isPullback)
open PhilipponEtaleChartDivisor (genericFiberUnitsEquiv genericFiberSectionsEquiv_appTop)
open PhilipponEtaleClosedPushforward (pushforward)
open PhilipponEtaleCohomologyRestrictionComp (sectionsEquiv_restrict_along_chart)
open PhilipponEtaleCurveDivisorReduction (divisorSheaf)
open PhilipponEtaleDivisorChartExactness (genericUnits genericFiberUnitsEquiv_restrict divisorSectionsEquiv_divisorAt)
open PhilipponEtaleDivisorSequence (HasDivisorChartValues)
open PhilipponEtaleGlobalDivisorClasses (globalDivisorEquiv globalDivisorEquiv_restrict_closedPoint restrictGlobal)
open PhilipponEtalePrimeTorsionComparison (restrict)
open PhilipponEtaleDivisorSections (divisorSectionsEquiv divisorSectionsEquiv_restrict_closedPoint)
open PhilipponEtaleTwoAffineFilteredSections (AffineLifting)
open PhilipponIntegralAffineEtaleSite (integralAffine)
open PhilipponEtaleSmallSite (pullbackAdjunction pullbackSheaves)
open PhilipponKummerBaseChange (unitsComparison unitsToPushforward)
open PhilipponKummerSequence (units)

noncomputable section

namespace PhilipponEtaleDivisorScalarExtension

universe u

local instance (Z : Scheme.{u}) [IsIntegral Z] : Nonempty (⊤ : Z.Opens) :=
  ⟨⟨genericPoint Z, trivial⟩⟩

private abbrev Chart (Z : Scheme.{u}) := (integralAffine Z).FullSubcategory

private def chartDivisors {Z : Scheme.{u}} [JacobsonSpace Z] [QuasiSeparatedSpace Z]
    (hLift : AffineLifting.{u}) (U : Chart Z) :
    (sectionsAt U.obj.hom).obj (divisorSheaf Z) ≃+ (closedPoints U.obj.left →₀ ℤ) := by
  let f : U.obj.left ⟶ Z := U.obj.hom
  let : Etale f := inferInstanceAs (Etale U.obj.hom)
  let : IsAffine U.obj.left := U.property.2
  let : QuasiCompact f := inferInstance
  let : LocallyQuasiFinite f :=
    PhilipponEtaleCoverRefinement.locallyQuasiFinite_of_quasiCompact_etale f
  exact divisorSectionsEquiv hLift f

private theorem chartDivisors_restrict {Z : Scheme.{u}} [JacobsonSpace Z] [QuasiSeparatedSpace Z]
    (hLift : AffineLifting.{u}) {U V : Chart Z} (g : U.obj ⟶ V.obj)
    (s : (sectionsAt V.obj.hom).obj (divisorSheaf Z)) (y : closedPoints U.obj.left)
    (hy : IsClosed ({g.left y.val} : Set V.obj.left)) :
    chartDivisors hLift U ((divisorSheaf Z).obj.map g.op s) y =
      chartDivisors hLift V s ⟨g.left y.val, hy⟩ := by
  let : IsAffine U.obj.left := U.property.2
  let : IsAffine V.obj.left := V.property.2
  let f : U.obj.left ⟶ Z := U.obj.hom
  let b : V.obj.left ⟶ Z := V.obj.hom
  let : QuasiCompact U.obj.hom := inferInstanceAs (QuasiCompact f)
  let : QuasiCompact V.obj.hom := inferInstanceAs (QuasiCompact b)
  let : LocallyQuasiFinite U.obj.hom :=
    PhilipponEtaleCoverRefinement.locallyQuasiFinite_of_quasiCompact_etale U.obj.hom
  let : LocallyQuasiFinite V.obj.hom :=
    PhilipponEtaleCoverRefinement.locallyQuasiFinite_of_quasiCompact_etale V.obj.hom
  exact divisorSectionsEquiv_restrict_closedPoint hLift g s y hy

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
  {X Y : Scheme.{u}} (r : X ⟶ Spec (.of K)) [LocallyOfFiniteType r]
  (s : Y ⟶ Spec (.of E)) [LocallyOfFiniteType s] (a : Y ⟶ X)
  (h : IsPullback s a (Spec.map (CommRingCat.ofHom (algebraMap K E))) r)

private abbrev extendedChart (U : Chart X) : Y.Etale := (baseChange a).obj U.obj
private abbrev projection (U : Chart X) : (extendedChart a U).left ⟶ U.obj.left :=
  pullback.fst U.obj.hom a

include h in
omit [IsAlgClosed K] [LocallyOfFiniteType r] [LocallyOfFiniteType s] in
private theorem isPullback_extendedChart (U : Chart X) :
    IsPullback ((extendedChart a U).hom ≫ s) (projection a U)
      (Spec.map (CommRingCat.ofHom (algebraMap K E))) (U.obj.hom ≫ r) :=
  ((IsPullback.of_hasPullback U.obj.hom a).paste_vert h.flip).flip

/-- Base change takes an integral affine étale chart to an integral affine
étale chart over the extended field. -/
def liftChart (U : Chart X) : Chart Y := by
  let f : U.obj.left ⟶ X := U.obj.hom
  let : IsIntegral U.obj.left := U.property.1
  let : IsAffine U.obj.left := U.property.2
  let : IsAffineHom a := MorphismProperty.of_isPullback h inferInstance
  let : IsAffineHom (projection a U) := MorphismProperty.pullback_fst f a inferInstance
  refine ⟨extendedChart a U, ⟨?_, isAffine_of_isAffineHom (projection a U)⟩⟩
  exact PhilipponIntegralFieldExtension.isIntegral_of_baseChange (algebraMap K E) (f ≫ r)
    ((extendedChart a U).hom ≫ s) (projection a U) (isPullback_extendedChart r s a h U)

variable [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]

/-- Pull back a divisor section on an integral affine chart by sending
each closed-point coefficient to the corresponding closed point after extension. -/
def chartComparison (hLift : AffineLifting.{u}) (U : Chart X) :
    (sectionsAt U.obj.hom).obj (divisorSheaf X) →+
      (sectionsAt (extendedChart a U).hom).obj (divisorSheaf Y) := by
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace r
  let : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace s
  exact (chartDivisors hLift (liftChart r s a h U)).symm.toAddMonoidHom.comp
    ((pullbackDivisors (U.obj.hom ≫ r) ((extendedChart a U).hom ≫ s) (projection a U)
      (isPullback_extendedChart r s a h U)).comp (chartDivisors hLift U).toAddMonoidHom)

theorem chartComparison_divisors (hLift : AffineLifting.{u}) (U : Chart X)
    (b : (sectionsAt U.obj.hom).obj (divisorSheaf X)) :
    let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace r
    let : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace s
    chartDivisors hLift (liftChart r s a h U) (chartComparison r s a h hLift U b) =
      pullbackDivisors (U.obj.hom ≫ r) ((extendedChart a U).hom ≫ s) (projection a U)
        (isPullback_extendedChart r s a h U) (chartDivisors hLift U b) := by
  intro _ _
  exact (chartDivisors hLift (liftChart r s a h U)).apply_symm_apply _

omit [IsAlgClosed K] [LocallyOfFiniteType r] [QuasiSeparatedSpace X] in
private theorem chartDimension [SmoothOfRelativeDimension 1 r] (U : Chart X) :
    topologicalKrullDim U.obj.left = 1 := by
  let f : U.obj.left ⟶ X := U.obj.hom
  let : Etale f := inferInstanceAs (Etale U.obj.hom)
  let : IsIntegral U.obj.left := U.property.1
  let : SmoothOfRelativeDimension 1 (f ≫ r) := inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (f ≫ r))
  exact PhilipponSmoothRelativeDimension.dimension_eq_of_smoothOfRelativeDimension K (f ≫ r) 1

/-- The chart-wise comparison of divisor sections respects restriction. -/
theorem chartComparison_naturality [SmoothOfRelativeDimension 1 r] (hLift : AffineLifting.{u})
    {U V : Chart X} (g : U.obj ⟶ V.obj) (b : (sectionsAt V.obj.hom).obj (divisorSheaf X)) :
    chartComparison r s a h hLift U ((divisorSheaf X).obj.map g.op b) =
      (divisorSheaf Y).obj.map ((baseChange a).map g).op (chartComparison r s a h hLift V b) := by
  let U' := liftChart r s a h U
  let V' := liftChart r s a h V
  let q : U.obj.left ⟶ V.obj.left := g.left
  let g' : U'.obj ⟶ V'.obj := (baseChange a).map g
  let q' : U'.obj.left ⟶ V'.obj.left := g'.left
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace r
  let : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace s
  let : JacobsonSpace V.obj.left := LocallyOfFiniteType.jacobsonSpace (V.obj.hom ≫ r)
  let : JacobsonSpace V'.obj.left := LocallyOfFiniteType.jacobsonSpace (V'.obj.hom ≫ s)
  let : Etale q := inferInstanceAs (Etale g.left)
  let : Etale q' := inferInstanceAs (Etale g'.left)
  let : IsIntegral U.obj.left := U.property.1
  let : IsIntegral V.obj.left := V.property.1
  let : IsDominant q := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace q q.isOpenMap⟩
  have hw : q' ≫ projection a V = projection a U ≫ q := (map_isPullback a g).w.symm
  apply (chartDivisors hLift U').injective
  ext y
  have hy : IsClosed ({q' y.val} : Set V'.obj.left) := q'.closePoints_subset_preimage_closedPoints y.property
  change chartDivisors hLift U' (chartComparison r s a h hLift U ((divisorSheaf X).obj.map g.op b)) y =
    chartDivisors hLift U' ((divisorSheaf Y).obj.map g'.op (chartComparison r s a h hLift V b)) y
  rw [chartDivisors_restrict hLift g' _ y hy]
  change chartDivisors hLift (liftChart r s a h U) (chartComparison r s a h hLift U _) y =
    chartDivisors hLift (liftChart r s a h V) (chartComparison r s a h hLift V _) _
  rw [chartComparison_divisors, chartComparison_divisors]
  exact pullbackDivisors_restrict (X := V.obj.left) (Y := V'.obj.left)
    (X' := U.obj.left) (Y' := U'.obj.left) (V.obj.hom ≫ r) (V'.obj.hom ≫ s) (projection a V)
    (isPullback_extendedChart r s a h V) (U.obj.hom ≫ r) (U'.obj.hom ≫ s) (projection a U)
    (isPullback_extendedChart r s a h U) q q' hw (chartDimension r V) (chartDimension r U).le _ _
    (fun x => chartDivisors_restrict hLift g b x (q.closePoints_subset_preimage_closedPoints x.property)) y

/-- The chart-wise maps give an actual comparison of the étale divisor
sheaves by descent from the integral affine étale site. -/
theorem exists_divisorToPushforward [SmoothOfRelativeDimension 1 r] (hLift : AffineLifting.{u}) :
    ∃ v : divisorSheaf X ⟶ (pushforward a).obj (divisorSheaf Y), ∀ U : Chart X,
      v.hom.app (op U.obj) = AddCommGrpCat.ofHom (chartComparison r s a h hLift U) := by
  let : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  let G := (integralAffine X).ι
  let : G.IsCoverDense X.smallEtaleTopology :=
    PhilipponEtaleDivisorSequence.integralAffine_isCoverDense_of_smooth K r
  let F := divisorSheaf X
  let P := (pushforward a).obj (divisorSheaf Y)
  let t : G.op ⋙ F.obj ⟶ G.op ⋙ P.obj := by
    refine { app := fun U => AddCommGrpCat.ofHom (chartComparison r s a h hLift U.unop)
             naturality := ?_ }
    intro U V g
    apply ConcreteCategory.hom_ext
    intro b
    exact chartComparison_naturality r s a h hLift g.unop.hom b
  obtain ⟨v, hv⟩ := (Functor.whiskerLeft_obj_map_bijective_of_isCoverDense
    X.smallEtaleTopology G F.obj P.obj P.property).surjective t
  exact ⟨⟨v⟩, fun U => NatTrans.congr_app hv (op U)⟩

private def chartUnits {L : Type u} [Field L] {Z : Scheme.{u}} [IsIntegral Z] [QuasiSeparatedSpace Z]
    (t : Z ⟶ Spec (.of L)) [LocallyOfFiniteType t] (U : Chart Z) :
    let : IsIntegral U.obj.left := U.property.1
    (sectionsAt U.obj.hom).obj (genericUnits Z) ≃+ Additive U.obj.left.functionFieldˣ := by
  intro _
  let f : U.obj.left ⟶ Z := U.obj.hom
  let : Etale f := inferInstanceAs (Etale U.obj.hom)
  let : IsAffine U.obj.left := U.property.2
  let : QuasiCompact f := inferInstance
  let : LocallyQuasiFinite f :=
    PhilipponEtaleCoverRefinement.locallyQuasiFinite_of_quasiCompact_etale f
  let : IsLocallyNoetherian U.obj.left := LocallyOfFiniteType.isLocallyNoetherian (f ≫ t)
  let : IsDominant f := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace f f.isOpenMap⟩
  exact genericFiberUnitsEquiv f

private theorem chartUnits_restrict {L : Type u} [Field L] {Z : Scheme.{u}} [IsIntegral Z] [QuasiSeparatedSpace Z]
    (t : Z ⟶ Spec (.of L)) [LocallyOfFiniteType t] {U V : Chart Z} (g : U.obj ⟶ V.obj)
    (b : (sectionsAt V.obj.hom).obj (genericUnits Z)) :
    let : IsIntegral U.obj.left := U.property.1
    let : IsIntegral V.obj.left := V.property.1
    let : IsDominant g.left := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace g.left g.left.isOpenMap⟩
    chartUnits t U ((genericUnits Z).obj.map g.op b) =
      (Units.map (pullbackFunctionField g.left).toMonoidHom).toAdditive (chartUnits t V b) := by
  intro _ _ _
  let f : U.obj.left ⟶ Z := U.obj.hom
  let d : V.obj.left ⟶ Z := V.obj.hom
  let : Etale f := inferInstanceAs (Etale U.obj.hom)
  let : Etale d := inferInstanceAs (Etale V.obj.hom)
  let : IsAffine U.obj.left := U.property.2
  let : IsAffine V.obj.left := V.property.2
  let : QuasiCompact U.obj.hom := inferInstanceAs (QuasiCompact f)
  let : QuasiCompact V.obj.hom := inferInstanceAs (QuasiCompact d)
  let : LocallyQuasiFinite U.obj.hom :=
    PhilipponEtaleCoverRefinement.locallyQuasiFinite_of_quasiCompact_etale f
  let : LocallyQuasiFinite V.obj.hom :=
    PhilipponEtaleCoverRefinement.locallyQuasiFinite_of_quasiCompact_etale d
  let : IsLocallyNoetherian U.obj.left := LocallyOfFiniteType.isLocallyNoetherian (f ≫ t)
  let : IsLocallyNoetherian V.obj.left := LocallyOfFiniteType.isLocallyNoetherian (d ≫ t)
  let : IsDominant U.obj.hom := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace f f.isOpenMap⟩
  let : IsDominant V.obj.hom := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace d d.isOpenMap⟩
  exact genericFiberUnitsEquiv_restrict g b

include h in
omit [IsAlgClosed K] [LocallyOfFiniteType r] [LocallyOfFiniteType s]
  [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y] in
private theorem projection_surjective (U : Chart X) : Surjective (projection a U) := by
  let m := Spec.map (CommRingCat.ofHom (algebraMap K E))
  let : Surjective m := ⟨fun x => ⟨(default : PrimeSpectrum E), Subsingleton.elim _ x⟩⟩
  let : Surjective a := MorphismProperty.of_isPullback h (inferInstance : Surjective m)
  exact MorphismProperty.pullback_fst U.obj.hom a inferInstance

variable [IsIntegral X] [IsIntegral Y]

private def genericUnitsComparison (U : Chart X) :
    (sectionsAt U.obj.hom).obj (genericUnits X) →+
      (sectionsAt (extendedChart a U).hom).obj (genericUnits Y) := by
  let U' := liftChart r s a h U
  let : IsIntegral U.obj.left := U.property.1
  let : IsIntegral (extendedChart a U).left := U'.property.1
  let : Surjective (projection a U) := projection_surjective r s a h U
  exact (chartUnits s U').symm.toAddMonoidHom.comp
    (((Units.map (pullbackFunctionField (projection a U)).toMonoidHom).toAdditive).comp
      (chartUnits r U).toAddMonoidHom)

private theorem genericUnitsComparison_units (U : Chart X) (b : (sectionsAt U.obj.hom).obj (genericUnits X)) :
    let U' := liftChart r s a h U
    let : IsIntegral U.obj.left := U.property.1
    let : IsIntegral (extendedChart a U).left := U'.property.1
    let : Surjective (projection a U) := projection_surjective r s a h U
    chartUnits s U' (genericUnitsComparison r s a h U b) =
      (Units.map (pullbackFunctionField (projection a U)).toMonoidHom).toAdditive (chartUnits r U b) := by
  intro U' _ _ _
  exact (chartUnits s U').apply_symm_apply _

private theorem genericUnitsComparison_naturality {U V : Chart X} (g : U.obj ⟶ V.obj)
    (b : (sectionsAt V.obj.hom).obj (genericUnits X)) :
    genericUnitsComparison r s a h U ((genericUnits X).obj.map g.op b) =
      (genericUnits Y).obj.map ((baseChange a).map g).op (genericUnitsComparison r s a h V b) := by
  let U' := liftChart r s a h U
  let V' := liftChart r s a h V
  let g' : U'.obj ⟶ V'.obj := (baseChange a).map g
  let : IsIntegral U.obj.left := U.property.1
  let : IsIntegral V.obj.left := V.property.1
  let : IsIntegral U'.obj.left := U'.property.1
  let : IsIntegral V'.obj.left := V'.property.1
  let : IsIntegral (extendedChart a U).left := U'.property.1
  let : IsIntegral (extendedChart a V).left := V'.property.1
  let : Surjective (projection a U) := projection_surjective r s a h U
  let : Surjective (projection a V) := projection_surjective r s a h V
  let : IsDominant g.left := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace g.left g.left.isOpenMap⟩
  let : IsDominant g'.left := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace g'.left g'.left.isOpenMap⟩
  apply (chartUnits s U').injective
  change chartUnits s (liftChart r s a h U) (genericUnitsComparison r s a h U _) =
    chartUnits s U' ((genericUnits Y).obj.map g'.op (genericUnitsComparison r s a h V b))
  rw [genericUnitsComparison_units]
  rw [chartUnits_restrict r g, chartUnits_restrict s g']
  change _ = (Units.map (pullbackFunctionField g'.left).toMonoidHom).toAdditive
    (chartUnits s (liftChart r s a h V) (genericUnitsComparison r s a h V b))
  rw [genericUnitsComparison_units]
  apply Units.ext
  let w := (chartUnits r V b).toMul
  change (pullbackFunctionField (projection a U)) ((pullbackFunctionField g.left) (w : V.obj.left.functionField)) =
    (pullbackFunctionField g'.left) ((pullbackFunctionField (projection a V)) (w : V.obj.left.functionField))
  change ((pullbackFunctionField (projection a U)).comp (pullbackFunctionField g.left)) w =
    ((pullbackFunctionField g'.left).comp (pullbackFunctionField (projection a V))) w
  rw [← pullbackFunctionField_comp, ← pullbackFunctionField_comp]
  exact congrArg (fun m : V.obj.left.functionField →+* U'.obj.left.functionField => m w)
    (pullbackFunctionField_congr (map_isPullback a g).w)

/-- Pullback of rational units on integral affine charts defines a map to
the direct image of the generic-units sheaf on the scalar extension. -/
theorem exists_genericUnitsToPushforward [SmoothOfRelativeDimension 1 r] :
    ∃ v : genericUnits X ⟶ (pushforward a).obj (genericUnits Y), ∀ U : Chart X,
      v.hom.app (op U.obj) = AddCommGrpCat.ofHom (genericUnitsComparison r s a h U) := by
  let : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  let G := (integralAffine X).ι
  let : G.IsCoverDense X.smallEtaleTopology :=
    PhilipponEtaleDivisorSequence.integralAffine_isCoverDense_of_smooth K r
  let F := genericUnits X
  let P := (pushforward a).obj (genericUnits Y)
  let t : G.op ⋙ F.obj ⟶ G.op ⋙ P.obj := by
    refine { app := fun U => AddCommGrpCat.ofHom (genericUnitsComparison r s a h U.unop)
             naturality := ?_ }
    intro U V g
    apply ConcreteCategory.hom_ext
    intro b
    exact genericUnitsComparison_naturality r s a h g.unop.hom b
  obtain ⟨v, hv⟩ := (Functor.whiskerLeft_obj_map_bijective_of_isCoverDense
    X.smallEtaleTopology G F.obj P.obj P.property).surjective t
  exact ⟨⟨v⟩, fun U => NatTrans.congr_app hv (op U)⟩

private theorem chartUnits_unitsToPushforward {L : Type u} [Field L] {Z : Scheme.{u}}
    [IsIntegral Z] [QuasiSeparatedSpace Z] (t : Z ⟶ Spec (.of L)) [LocallyOfFiniteType t]
    (U : Chart Z) (b : (sectionsAt U.obj.hom).obj (units Z)) :
    let : IsIntegral U.obj.left := U.property.1
    chartUnits t U ((unitsToPushforward (Z.fromSpecResidueField (genericPoint Z))).hom.app (op U.obj) b) =
      (Units.map (U.obj.left.germToFunctionField ⊤).hom.toMonoidHom).toAdditive b := by
  intro _
  let f : U.obj.left ⟶ Z := U.obj.hom
  let : Etale f := inferInstanceAs (Etale U.obj.hom)
  let : IsAffine U.obj.left := U.property.2
  let : QuasiCompact f := inferInstance
  let : LocallyQuasiFinite f :=
    PhilipponEtaleCoverRefinement.locallyQuasiFinite_of_quasiCompact_etale f
  let : IsLocallyNoetherian U.obj.left := LocallyOfFiniteType.isLocallyNoetherian (f ≫ t)
  let : IsDominant f := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace f f.isOpenMap⟩
  let x : Additive Γ(U.obj.left, ⊤)ˣ := b
  apply Units.ext
  exact genericFiberSectionsEquiv_appTop f (x.toMul : Γ(U.obj.left, ⊤))

private theorem chartComparison_comm_units (U : Chart X) (b : (sectionsAt U.obj.hom).obj (units X)) :
    genericUnitsComparison r s a h U
        ((unitsToPushforward (X.fromSpecResidueField (genericPoint X))).hom.app (op U.obj) b) =
      (unitsToPushforward (Y.fromSpecResidueField (genericPoint Y))).hom.app (op (extendedChart a U))
        ((unitsToPushforward a).hom.app (op U.obj) b) := by
  let U' := liftChart r s a h U
  let : IsIntegral U.obj.left := U.property.1
  let : IsIntegral U'.obj.left := U'.property.1
  let : IsIntegral (extendedChart a U).left := U'.property.1
  let : Surjective (projection a U) := projection_surjective r s a h U
  apply (chartUnits s U').injective
  change chartUnits s (liftChart r s a h U) (genericUnitsComparison r s a h U _) =
    chartUnits s U' ((unitsToPushforward (Y.fromSpecResidueField (genericPoint Y))).hom.app (op U'.obj) _)
  rw [genericUnitsComparison_units, chartUnits_unitsToPushforward, chartUnits_unitsToPushforward]
  apply Units.ext
  let x : Additive Γ(U.obj.left, ⊤)ˣ := b
  change (pullbackFunctionField (projection a U)) (U.obj.left.germToFunctionField ⊤ (x.toMul : Γ(U.obj.left, ⊤))) =
    U'.obj.left.germToFunctionField ⊤ ((projection a U).appTop (x.toMul : Γ(U.obj.left, ⊤)))
  exact pullbackFunctionField_appTop (projection a U) _

private theorem chartDivisors_divisor {L : Type u} [Field L] {Z : Scheme.{u}}
    [IsIntegral Z] [QuasiSeparatedSpace Z] (t : Z ⟶ Spec (.of L))
    [LocallyOfFiniteType t] [SmoothOfRelativeDimension 1 t]
    (hLift : AffineLifting.{u}) {v : genericUnits Z ⟶ divisorSheaf Z} (hv : HasDivisorChartValues hLift L t v)
    (U : Chart Z) (b : (sectionsAt U.obj.hom).obj (genericUnits Z)) :
    let : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace t
    let : IsIntegral U.obj.left := U.property.1
    let : IsLocallyNoetherian U.obj.left := LocallyOfFiniteType.isLocallyNoetherian (U.obj.hom ≫ t)
    let : IsAffine U.obj.left := U.property.2
    let : IsNoetherian U.obj.left := ⟨⟩
    chartDivisors hLift U (v.hom.app (op U.obj) b) =
      principalDivisor U.obj.left (chartDimension t U).le (chartUnits t U b) := by
  intro _ _ _ _ _
  let f : U.obj.left ⟶ Z := U.obj.hom
  let : Etale f := inferInstanceAs (Etale U.obj.hom)
  let : QuasiCompact f := inferInstance
  let : LocallyQuasiFinite f :=
    PhilipponEtaleCoverRefinement.locallyQuasiFinite_of_quasiCompact_etale f
  let : IsDominant f := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace f f.isOpenMap⟩
  rw [hv U (chartDimension t U).le]
  exact divisorSectionsEquiv_divisorAt hLift f (chartDimension t U).le b

private theorem chartComparison_comm_divisor [SmoothOfRelativeDimension 1 r]
    [SmoothOfRelativeDimension 1 s] (hLift : AffineLifting.{u})
    {v : genericUnits X ⟶ divisorSheaf X} {v' : genericUnits Y ⟶ divisorSheaf Y}
    (hv : HasDivisorChartValues hLift K r v) (hv' : HasDivisorChartValues hLift E s v')
    (U : Chart X) (b : (sectionsAt U.obj.hom).obj (genericUnits X)) :
    chartComparison r s a h hLift U (v.hom.app (op U.obj) b) =
      v'.hom.app (op (extendedChart a U)) (genericUnitsComparison r s a h U b) := by
  let U' := liftChart r s a h U
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace r
  let : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace s
  let : IsIntegral U.obj.left := U.property.1
  let : IsIntegral (extendedChart a U).left := U'.property.1
  let : IsAffine U.obj.left := U.property.2
  let : IsAffine (extendedChart a U).left := U'.property.2
  let : IsLocallyNoetherian U.obj.left := LocallyOfFiniteType.isLocallyNoetherian (U.obj.hom ≫ r)
  let : IsLocallyNoetherian (extendedChart a U).left :=
    LocallyOfFiniteType.isLocallyNoetherian ((extendedChart a U).hom ≫ s)
  let : IsNoetherian U.obj.left := ⟨⟩
  let : IsNoetherian (extendedChart a U).left := ⟨⟩
  let : Surjective (projection a U) := projection_surjective r s a h U
  let : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  let : Smooth s := SmoothOfRelativeDimension.smooth 1 s
  let : Etale U.obj.hom := inferInstanceAs (Etale U.obj.hom)
  let : Etale (extendedChart a U).hom := inferInstanceAs (Etale (extendedChart a U).hom)
  apply (chartDivisors hLift U').injective
  change chartDivisors hLift (liftChart r s a h U) (chartComparison r s a h hLift U _) =
    chartDivisors hLift U' (v'.hom.app (op U'.obj) (genericUnitsComparison r s a h U b))
  rw [chartComparison_divisors, chartDivisors_divisor r hLift hv, chartDivisors_divisor s hLift hv']
  change _ = principalDivisor (extendedChart a U).left (chartDimension s U').le
    (chartUnits s (liftChart r s a h U) (genericUnitsComparison r s a h U b))
  rw [genericUnitsComparison_units]
  exact pullback_principalDivisor (X := U.obj.left) (Y := (extendedChart a U).left)
    (U.obj.hom ≫ r) ((extendedChart a U).hom ≫ s) (projection a U) (isPullback_extendedChart r s a h U)
    (chartDimension r U) (chartDimension s U') (PhilipponSmoothSchemeRegular.stalk K (U.obj.hom ≫ r))
    (PhilipponSmoothSchemeRegular.stalk E ((extendedChart a U).hom ≫ s)) (chartUnits r U b)

omit [IsAlgClosed K] [LocallyOfFiniteType r] [QuasiSeparatedSpace X] [IsIntegral X] in
private theorem hom_ext_on_charts [SmoothOfRelativeDimension 1 r]
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {f g : F ⟶ G}
    (e : ∀ U : Chart X, f.hom.app (op U.obj) = g.hom.app (op U.obj)) : f = g := by
  let : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  let ι := (integralAffine X).ι
  let : ι.IsCoverDense X.smallEtaleTopology :=
    PhilipponEtaleDivisorSequence.integralAffine_isCoverDense_of_smooth K r
  apply Sheaf.hom_ext
  apply (Functor.whiskerLeft_obj_map_bijective_of_isCoverDense
    X.smallEtaleTopology ι F.obj G.obj G.property).injective
  exact NatTrans.ext (funext fun U => e U.unop)

/-- Pullback of regular units, rational units, and divisors gives a morphism
of étale divisor sequences. The divisor component is the adjoint of the
chart-wise pullback of divisors. -/
theorem exists_sequenceComparison [SmoothOfRelativeDimension 1 r] [SmoothOfRelativeDimension 1 s]
    (hLift : AffineLifting.{u})
    {v : genericUnits X ⟶ divisorSheaf X} {v' : genericUnits Y ⟶ divisorSheaf Y}
    (hv : HasDivisorChartValues hLift K r v) (hv' : HasDivisorChartValues hLift E s v')
    {hz : unitsToPushforward (X.fromSpecResidueField (genericPoint X)) ≫ v = 0}
    {hz' : unitsToPushforward (Y.fromSpecResidueField (genericPoint Y)) ≫ v' = 0} :
    ∃ (d : divisorSheaf X ⟶ (pushforward a).obj (divisorSheaf Y))
      (c : (ShortComplex.mk _ _ hz).map (pullbackSheaves a) ⟶ ShortComplex.mk _ _ hz'),
      c.τ₁ = unitsComparison a ∧
      c.τ₃ = ((pullbackAdjunction a).homEquiv _ _).symm d ∧
      ∀ U : Chart X, d.hom.app (op U.obj) = AddCommGrpCat.ofHom (chartComparison r s a h hLift U) := by
  let i : units X ⟶ genericUnits X := unitsToPushforward (X.fromSpecResidueField (genericPoint X))
  let i' : units Y ⟶ genericUnits Y := unitsToPushforward (Y.fromSpecResidueField (genericPoint Y))
  let e := pullbackAdjunction a
  obtain ⟨g, hg⟩ := exists_genericUnitsToPushforward r s a h
  obtain ⟨d, hd⟩ := exists_divisorToPushforward r s a h hLift
  have h₁ : i ≫ g = unitsToPushforward a ≫ (pushforward a).map i' := by
    apply hom_ext_on_charts r
    intro U
    apply ConcreteCategory.hom_ext
    intro b
    change g.hom.app (op U.obj) (i.hom.app (op U.obj) b) = _
    rw [hg]
    exact chartComparison_comm_units r s a h U b
  have h₂ : v ≫ d = g ≫ (pushforward a).map v' := by
    apply hom_ext_on_charts r
    intro U
    apply ConcreteCategory.hom_ext
    intro b
    change d.hom.app (op U.obj) (v.hom.app (op U.obj) b) =
      v'.hom.app (op (extendedChart a U)) (g.hom.app (op U.obj) b)
    rw [hg, hd]
    exact chartComparison_comm_divisor r s a h hLift hv hv' U b
  refine ⟨d, { τ₁ := unitsComparison a, τ₂ := (e.homEquiv _ _).symm g,
                τ₃ := (e.homEquiv _ _).symm d, comm₁₂ := ?_, comm₂₃ := ?_ }, rfl, rfl, hd⟩
  · change (e.homEquiv _ _).symm (unitsToPushforward a) ≫ i' =
      (pullbackSheaves a).map i ≫ (e.homEquiv _ _).symm g
    rw [← e.homEquiv_naturality_left_symm, ← e.homEquiv_naturality_right_symm, h₁]
  · change (e.homEquiv _ _).symm g ≫ v' =
      (pullbackSheaves a).map v ≫ (e.homEquiv _ _).symm d
    rw [← e.homEquiv_naturality_left_symm, ← e.homEquiv_naturality_right_symm, h₂]

/-- Under the global divisor equivalences, restriction along a scalar extension
is the pullback of formal sums of closed points. -/
theorem globalDivisorEquiv_restrict_scalarExtension [X.IsSeparated] [Y.IsSeparated]
    (hLift : AffineLifting.{u})
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hX : U ⊔ V = ⊤)
    (U' V' : Y.Opens) (hU' : IsAffineOpen U') (hV' : IsAffineOpen V') (hY : U' ⊔ V' = ⊤)
    (d : divisorSheaf X ⟶ (pushforward a).obj (divisorSheaf Y))
    (hd : ∀ W : Chart X, d.hom.app (op W.obj) = AddCommGrpCat.ofHom (chartComparison r s a h hLift W))
    (z : (divisorSheaf X).H 0) :
    globalDivisorEquiv hLift U' V' hU' hV' hY
      (Sheaf.H.map (((pullbackAdjunction a).homEquiv _ _).symm d) 0 (restrict a (divisorSheaf X) 0 z)) =
    pullbackDivisors r s a h (globalDivisorEquiv hLift U V hU hV hX z) := by
  let z' := Sheaf.H.map (((pullbackAdjunction a).homEquiv _ _).symm d) 0
    (restrict a (divisorSheaf X) 0 z)
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace r
  let : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace s
  ext y
  obtain ⟨O, hO, hy, _⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := a y.val) (U := ⊤) trivial
  let : Nonempty O := ⟨⟨a y.val, hy⟩⟩
  let W : Chart X := ⟨Scheme.Etale.mk O.ι, ⟨inferInstanceAs (IsIntegral O.toScheme), hO⟩⟩
  let W' := liftChart r s a h W
  let f : W.obj.left ⟶ X := W.obj.hom
  let f' : W'.obj.left ⟶ Y := W'.obj.hom
  let p := projection a W
  let : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion O.ι)
  let : IsOpenImmersion f' := MorphismProperty.pullback_snd f a inferInstance
  let : IsAffine W.obj.left := W.property.2
  let : IsAffine W'.obj.left := W'.property.2
  let : QuasiCompact f := inferInstance
  let : QuasiCompact f' := inferInstance
  let : LocallyQuasiFinite f :=
    PhilipponEtaleCoverRefinement.locallyQuasiFinite_of_quasiCompact_etale f
  let : LocallyQuasiFinite f' :=
    PhilipponEtaleCoverRefinement.locallyQuasiFinite_of_quasiCompact_etale f'
  have hrange : y.val ∈ Set.range f' := by
    change y.val ∈ Set.range (pullback.snd f a)
    rw [Scheme.Pullback.range_snd]
    exact ⟨⟨a y.val, hy⟩, rfl⟩
  obtain ⟨w, hw⟩ := hrange
  have hclosed : IsClosed ({w} : Set W'.obj.left) := by
    have he : f' ⁻¹' ({y.val} : Set Y) = {w} := by
      ext v
      change f' v = y.val ↔ v = w
      rw [← hw]
      exact f'.isOpenEmbedding.injective.eq_iff
    exact he ▸ y.property.preimage f'.continuous
  let w' : closedPoints W'.obj.left := ⟨w, hclosed⟩
  have hp : f (p w) = a y.val := by
    rw [← hw]
    exact congrArg (fun m : W'.obj.left ⟶ X => m w) (pullback.condition (f := f) (g := a))
  have hres : restrictGlobal f' (divisorSheaf Y) z' = d.hom.app (op W.obj) (restrictGlobal f (divisorSheaf X) z) :=
    sectionsEquiv_restrict_along_chart a d z W.obj
  have hcoeff : globalDivisorEquiv hLift U' V' hU' hV' hY z' y =
      chartDivisors hLift W' (chartComparison r s a h hLift W (restrictGlobal f (divisorSheaf X) z)) w' := by
    rw [hd W] at hres
    have he := globalDivisorEquiv_restrict_closedPoint hLift U' V' hU' hV' hY f' z' w'
    change chartDivisors hLift W' (restrictGlobal f' (divisorSheaf Y) z') w' = _ at he
    rw [hres] at he
    have hy' : (⟨f' w, f'.closePoints_subset_preimage_closedPoints hclosed⟩ : closedPoints Y) = y := Subtype.ext hw
    exact (he.trans (congrArg (globalDivisorEquiv hLift U' V' hU' hV' hY z') hy')).symm
  change globalDivisorEquiv hLift U' V' hU' hV' hY z' y = _
  rw [hcoeff]
  change chartDivisors hLift (liftChart r s a h W) (chartComparison r s a h hLift W _) w' = _
  rw [chartComparison_divisors]
  by_cases hc : IsClosed ({a y.val} : Set X)
  · have hc' : IsClosed ({p w} : Set W.obj.left) := by
      have he : f ⁻¹' ({a y.val} : Set X) = {p w} := by
        ext v
        change f v = a y.val ↔ v = p w
        rw [← hp]
        exact f.isOpenEmbedding.injective.eq_iff
      exact he ▸ hc.preimage f.continuous
    rw [pullbackDivisors_apply_of_closed r s a h _ y hc]
    refine (pullbackDivisors_apply_of_closed (X := W.obj.left) (Y := (extendedChart a W).left)
      (W.obj.hom ≫ r) ((extendedChart a W).hom ≫ s) (projection a W)
      (isPullback_extendedChart r s a h W) _ w' hc').trans ?_
    have he := globalDivisorEquiv_restrict_closedPoint hLift U V hU hV hX f z ⟨p w, hc'⟩
    exact he.trans (congrArg (globalDivisorEquiv hLift U V hU hV hX z) (Subtype.ext hp))
  · have hc' : ¬ IsClosed ({p w} : Set W.obj.left) := fun hc' =>
      hc (hp ▸ f.closePoints_subset_preimage_closedPoints hc')
    rw [pullbackDivisors_apply_of_not_closed r s a h _ y hc]
    exact pullbackDivisors_apply_of_not_closed (X := W.obj.left) (Y := (extendedChart a W).left)
      (W.obj.hom ≫ r) ((extendedChart a W).hom ≫ s) (projection a W)
      (isPullback_extendedChart r s a h W) _ w' hc'

end PhilipponEtaleDivisorScalarExtension
end

end


end


