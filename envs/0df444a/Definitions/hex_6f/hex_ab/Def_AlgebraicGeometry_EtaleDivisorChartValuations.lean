-- Prove2me | Definitions.hex_6f.hex_ab.Def_AlgebraicGeometry_EtaleDivisorChartValuations
-- name    : AlgebraicGeometry_EtaleDivisorChartValuations
-- status  : Definition
-- author  : @tomasz
-- created : 2026-12-02T06:29:52.950561+00:00
-- url     : https://prove2.me/theorems/6fab0b01-9a3e-5452-b042-02ecfa1a9fc7
-- title:
--   Valuation exactness on integral affine étale charts of a curve
-- statement:
--   On an integral affine étale chart the valuation map has the units as kernel and surjects on the closed-point divisors locally on the chart.
-- source:
--   Stacks Project, Theorem 59.68.1, https://stacks.math.columbia.edu/tag/03RH.

import Definitions.hex_06.hex_f8.Def_AlgebraicGeometry_EtaleFiniteCohomologyBaseChange
import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Definitions.hex_87.hex_32.Def_AlgebraicGeometry_EtaleModeledCech
import Definitions.hex_64.hex_c5.Def_AlgebraicGeometry_EtalePullbackAcyclicResolution
import Definitions.hex_45.hex_56.Def_AlgebraicGeometry_EtaleTwoAffineFilteredCohomology
import Theorems.hex_69.hex_e5.Thm_AlgebraicGeometry_Scheme_exists_finite_coproduct_strictlyHenselian_of_finite
import Theorems.hex_55.hex_a9.Thm_AlgebraicGeometry_toENat_trdeg_residueField_eq_topologicalKrullDim_closure

noncomputable section

section

set_option synthInstance.maxHeartbeats 240000

set_option maxHeartbeats 750000

set_option linter.style.haveILetI false

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

section
set_option autoImplicit false

namespace PhilipponDiscreteValuationDivisor

variable (R K : Type*) [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The inclusion of units of a discrete valuation ring into its fraction field. -/
def includeUnits : Additive Rˣ →+ Additive Kˣ :=
  (Units.map (algebraMap R K).toMonoidHom).toAdditive

theorem injective_includeUnits : Function.Injective (includeUnits R K) :=
  Units.map_injective (IsFractionRing.injective R K)

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- The normalized order of a nonzero fraction. -/
noncomputable def order : Additive Kˣ →+ ℤ where
  toFun x := WithZero.log (Ring.ordFrac R (x.toMul : K))
  map_zero' := by
    change WithZero.log (Ring.ordFrac R (1 : K)) = 0
    rw [map_one, WithZero.log_one]
  map_add' x y := by
    change WithZero.log (Ring.ordFrac R ((x.toMul : K) * (y.toMul : K))) = _
    rw [map_mul, WithZero.log_mul ((map_ne_zero _).mpr x.toMul.ne_zero)
      ((map_ne_zero _).mpr y.toMul.ne_zero)]

private def uniformizerUnit {π : R} (hπ : Irreducible π) : Additive Kˣ :=
  Additive.ofMul (Units.mk0 (algebraMap R K π) (fun h =>
    hπ.ne_zero (IsFractionRing.injective R K (h.trans (map_zero _).symm))))

/-- A uniformizer maps to one under the normalized order. -/
theorem order_uniformizer {π : R} (hπ : Irreducible π) :
    order R K (uniformizerUnit R K hπ) = 1 := by
  change WithZero.log (Ring.ordFrac R (algebraMap R K π)) = 1
  rw [Ring.ordFrac_irreducible hπ, WithZero.log_exp]

theorem surjective_order : Function.Surjective (order R K) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  intro n
  exact ⟨n • uniformizerUnit R K hπ, by simp [order_uniformizer]⟩

/-- The kernel of the order consists exactly of the units of the valuation ring. -/
theorem exact_order : Function.Exact (includeUnits R K) (order R K) := by
  intro x
  change WithZero.log (Ring.ordFrac R (x.toMul : K)) = 0 ↔ x ∈ Set.range (includeUnits R K)
  have hne : Ring.ordFrac R (x.toMul : K) ≠ 0 := (map_ne_zero _).mpr x.toMul.ne_zero
  have hlog : WithZero.log (Ring.ordFrac R (x.toMul : K)) = 0 ↔
      Ring.ordFrac R (x.toMul : K) = 1 := by
    constructor
    · intro h
      simpa only [WithZero.exp_log hne, WithZero.exp_zero] using congrArg WithZero.exp h
    · intro h
      rw [h, WithZero.log_one]
  rw [hlog]
  constructor
  · intro h
    change (x.toMul : K) ∈ MonoidHom.mker (Ring.ordFrac R) at h
    rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at h
    obtain ⟨a, ha, he⟩ := h
    let hu : IsUnit a := ha
    refine ⟨Additive.ofMul hu.unit, Units.ext ?_⟩
    change algebraMap R K (hu.unit : R) = (x.toMul : K)
    rwa [IsUnit.unit_spec]
  · rintro ⟨a, rfl⟩
    change Ring.ordFrac R (algebraMap R K (a.toMul : R)) = 1
    exact Ring.ordFrac_of_isUnit a.toMul.isUnit

/-- A map of fraction fields preserves the order if the compatible map of
valuation rings carries a uniformizer to a uniformizer. -/
theorem order_map_of_irreducible
    {S L : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field L] [Algebra S L] [IsFractionRing S L] (f : R →+* S) (g : K →+* L)
    (h : ∀ a, g (algebraMap R K a) = algebraMap S L (f a))
    {π : R} (hπ : Irreducible π) (hπ' : Irreducible (f π)) (x : Additive Kˣ) :
    order S L ((Units.map g.toMonoidHom).toAdditive x) = order R K x := by
  let G := (Units.map g.toMonoidHom).toAdditive
  let y := uniformizerUnit R K hπ
  have hy : G y = uniformizerUnit S L hπ' := Units.ext (h π)
  have hu (a : Additive Rˣ) :
      G (includeUnits R K a) = includeUnits S L ((Units.map f.toMonoidHom).toAdditive a) :=
    Units.ext (h a.toMul)
  let n := order R K x
  have hzero : order R K (x - n • y) = 0 := by
    simp [n, y, order_uniformizer]
  obtain ⟨a, ha⟩ := (exact_order R K (x - n • y)).mp hzero
  have hx : x = includeUnits R K a + n • y := by rw [ha, sub_add_cancel]
  have hz : order S L (G (includeUnits R K a)) = 0 := by
    rw [hu]
    exact (exact_order S L _).mpr ⟨_, rfl⟩
  change order S L (G x) = n
  rw [hx, map_add, map_zsmul, map_add, map_zsmul, hz, hy,
    order_uniformizer S L hπ']
  simp

/-- Local unramified maps of DVRs preserve normalized order. -/
theorem order_map_of_formallyUnramified
    {S L : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field L] [Algebra S L] [IsFractionRing S L] (f : R →+* S) [IsLocalHom f] (g : K →+* L)
    (h : ∀ a, g (algebraMap R K a) = algebraMap S L (f a))
    (hft : f.EssFiniteType) (hu : f.FormallyUnramified) (x : Additive Kˣ) :
    order S L ((Units.map g.toMonoidHom).toAdditive x) = order R K x := by
  let : Algebra R S := f.toAlgebra
  let : Algebra.EssFiniteType R S := hft
  let : Algebra.FormallyUnramified R S := hu
  have hmax : (IsLocalRing.maximalIdeal R).map f = IsLocalRing.maximalIdeal S :=
    Algebra.FormallyUnramified.map_maximalIdeal
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ' : Irreducible (f π) := by
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    rw [← hmax, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  exact order_map_of_irreducible R K f g h hπ hπ' x

end PhilipponDiscreteValuationDivisor
end


section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace PhilipponGenericDominance

lemma genericPoint_eq_of_dominant
    {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S]
    (q : X ⟶ S) [IsDominant q] : q (genericPoint X) = genericPoint S := by
  have h := (genericPoint_spec X).image q.continuous
  have hg : IsGenericPoint (q (genericPoint X)) (Set.univ : Set S) := by
    simpa only [Set.image_univ, q.denseRange.closure_range] using h
  exact hg.eq (genericPoint_spec S)

lemma genericFiber_inclusion
    {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S]
    (q : X ⟶ S) [IsDominant q] (η : S) (hη : IsGenericPoint η Set.univ) :
    IsDominant (q.fiberι η) := by
  have hηeq : η = genericPoint S := hη.eq (genericPoint_spec S)
  subst η
  constructor
  rw [denseRange_iff_closure_range]
  have hmem : genericPoint X ∈ Set.range (q.fiberι (genericPoint S)) := by
    refine ⟨(q.fiberHomeo (genericPoint S)).symm
      ⟨genericPoint X, genericPoint_eq_of_dominant q⟩, ?_⟩
    exact q.fiberι_fiberHomeo_symm _ _
  have hsub : ({genericPoint X} : Set X) ⊆ Set.range (q.fiberι (genericPoint S)) :=
    Set.singleton_subset_iff.mpr hmem
  have hcl : closure ({genericPoint X} : Set X) = Set.univ := genericPoint_spec X
  apply Set.eq_univ_of_forall
  intro x
  exact closure_mono hsub (hcl.symm ▸ Set.mem_univ x)

lemma of_recovered_generic_cover
    {C F Y X : Scheme.{u}} (e : C ⟶ Y) (f : Y ⟶ X) (a : C ⟶ F) (i : F ⟶ X)
    [Surjective a] [IsDominant i] (h : e ≫ f = a ≫ i) : IsDominant f := by
  haveI : IsDominant (e ≫ f) := by rw [h]; infer_instance
  exact IsDominant.of_comp e f

end PhilipponGenericDominance
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace PhilipponCurvePrincipalDivisor

universe u

private theorem eq_singleton_of_proper_irreducible_closed {T : Type*} [TopologicalSpace T]
    [IrreducibleSpace T] [QuasiSober T] [T0Space T]
    (hT : topologicalKrullDim T ≤ 1) {s : Set T} (hs : IsClosed s) (hi : IsIrreducible s)
    (hne : s ≠ Set.univ) : ∃ x, s = {x} := by
  let A : IrreducibleCloseds T := ⟨s, hi, hs⟩
  let B : IrreducibleCloseds T := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
  have hAB : A < B := lt_of_le_of_ne (Set.subset_univ _) (fun e =>
    hne (congrArg IrreducibleCloseds.carrier e))
  let x := hi.genericPoint
  have hx : IsGenericPoint x s := hi.isGenericPoint_genericPoint hs
  refine ⟨x, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hx.mem)⟩
  intro y hy
  apply Set.mem_singleton_iff.mpr
  let C : IrreducibleCloseds T := ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hCA : C ≤ A := closure_minimal (Set.singleton_subset_iff.mpr hy) hs
  by_contra hxy
  have hCA' : C < A := lt_of_le_of_ne hCA (fun e => hxy
    ((show IsGenericPoint y s from congrArg IrreducibleCloseds.carrier e).eq hx))
  let chain : LTSeries (IrreducibleCloseds T) :=
    ((RelSeries.singleton _ B).cons A (by simpa using hAB)).cons C (by simpa using hCA')
  have hlen : (2 : WithBot ℕ∞) ≤ topologicalKrullDim T := by
    simpa [chain, topologicalKrullDim] using Order.LTSeries.length_le_krullDim chain
  exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) (hlen.trans hT)

private theorem finite_of_isClosed_ne_univ {T : Type*} [TopologicalSpace T]
    [IrreducibleSpace T] [QuasiSober T] [T0Space T] [NoetherianSpace T]
    (hT : topologicalKrullDim T ≤ 1) {s : Set T} (hs : IsClosed s) (hne : s ≠ Set.univ) :
    s.Finite := by
  obtain ⟨S, hSf, hSc, hSi, hsS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  rw [hsS, Set.sUnion_eq_biUnion]
  refine hSf.biUnion (fun t ht => ?_)
  have hts : t ⊆ s := hsS.symm ▸ Set.subset_sUnion_of_mem ht
  have hne' : t ≠ Set.univ := fun he => hne (Set.eq_univ_of_univ_subset (he ▸ hts))
  obtain ⟨x, rfl⟩ := eq_singleton_of_proper_irreducible_closed hT (hSc t ht) (hSi t ht) hne'
  exact Set.finite_singleton x

private theorem isClosed_singleton_of_ne_genericPoint {X : Scheme.{u}} [IsIntegral X]
    (hX : topologicalKrullDim X ≤ 1) {x : X} (hx : x ≠ genericPoint X) :
    IsClosed ({x} : Set X) := by
  have hne : closure ({x} : Set X) ≠ Set.univ := fun e =>
    hx ((show IsGenericPoint x Set.univ from e).eq (genericPoint_spec X))
  obtain ⟨y, hy⟩ := eq_singleton_of_proper_irreducible_closed hX isClosed_closure
    isIrreducible_singleton.closure hne
  have hxy : x = y := Set.mem_singleton_iff.mp (hy ▸ subset_closure (Set.mem_singleton x))
  rw [hxy, ← hy]
  exact isClosed_closure

private theorem coheight_eq_one_of_ne_genericPoint {X : Scheme.{u}} [IsIntegral X]
    (hX : topologicalKrullDim X ≤ 1) {x : X} (hx : x ≠ genericPoint X) :
    Order.coheight x = 1 := by
  have hle : ((Order.coheight x : ℕ∞) : WithBot ℕ∞) ≤ 1 :=
    ((Order.coheight_le_krullDim x).trans_eq
      (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).symm).trans hX
  have hn : Order.coheight x ≠ 0 := by
    let : PartialOrder X := specializationOrder X
    intro h
    exact hx ((Order.coheight_eq_zero.mp h).eq_of_le (genericPoint_specializes x))
  exact le_antisymm (WithBot.coe_le_coe.mp hle) (Order.one_le_iff_ne_zero.mpr hn)

/-- A rational function on an integral Noetherian curve has only finitely
many nonzero orders. -/
theorem finite_support_ord (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    [NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1) (f : X.functionField) :
    (Function.support (X.ord f)).Finite := by
  by_cases hf : f = 0
  · subst f
    simp
  obtain ⟨U, _, g, hU, hg, hu⟩ := exists_isUnit_germ_eq X f hf
  let : Nonempty U := hU
  let x := Classical.choice hU
  have hne : (U : Set X)ᶜ ≠ Set.univ := fun e =>
    (show x.val ∉ (U : Set X)ᶜ from not_not_intro x.property) (e.symm ▸ Set.mem_univ x.val)
  refine (finite_of_isClosed_ne_univ hX U.isOpen.isClosed_compl hne).subset ?_
  intro y hy hyU
  exact hy (hg ▸ X.ord_of_isUnit hu hyU)

/-- Principal divisor on the closed points of an integral Noetherian curve. -/
noncomputable def principalDivisor (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    [NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1) :
    Additive X.functionFieldˣ →+ (closedPoints X →₀ ℤ) where
  toFun f := Finsupp.ofSupportFinite (fun z => X.ord (f.toMul : X.functionField) z.val)
    ((finite_support_ord X hX f.toMul).preimage Subtype.val_injective.injOn)
  map_zero' := by
    ext z
    change X.ord 1 z.val = 0
    have h := X.ord_mul (x := z.val) (f := 1) (g := 1) one_ne_zero one_ne_zero
    rw [one_mul] at h
    omega
  map_add' f g := by
    ext z
    exact X.ord_mul f.toMul.ne_zero g.toMul.ne_zero

/-- The coefficient at a codimension-one DVR point is its normalized local order. -/
theorem principalDivisor_apply (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    [NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1) (z : closedPoints X)
    [IsDiscreteValuationRing (X.presheaf.stalk z.val)]
    (hz : Order.coheight z.val = 1) (f : Additive X.functionFieldˣ) :
    principalDivisor X hX f z =
      PhilipponDiscreteValuationDivisor.order (X.presheaf.stalk z.val) X.functionField f := by
  change X.ord (f.toMul : X.functionField) z.val = WithZero.log _
  rw [X.ord_eq_unzero_ordHom hz f.toMul.ne_zero]
  exact WithZero.toAdd_unzero_eq_log _

/-- The generic stalk map of a dominant morphism of integral schemes. -/
noncomputable def pullbackFunctionField {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] : X.functionField →+* Y.functionField :=
  (X.presheaf.stalkSpecializes
    (specializes_of_eq (PhilipponGenericDominance.genericPoint_eq_of_dominant f)) ≫
      f.stalkMap (genericPoint Y)).hom

/-- The pullback on function fields commutes with the maps out of the local rings. -/
theorem pullbackFunctionField_algebraMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] (y : Y) (a : X.presheaf.stalk (f y)) :
    pullbackFunctionField f (algebraMap (X.presheaf.stalk (f y)) X.functionField a) =
      algebraMap (Y.presheaf.stalk y) Y.functionField (f.stalkMap y a) := by
  let e : f (genericPoint Y) ⤳ genericPoint X :=
    specializes_of_eq (PhilipponGenericDominance.genericPoint_eq_of_dominant f)
  change f.stalkMap (genericPoint Y) (X.presheaf.stalkSpecializes e
      (X.presheaf.stalkSpecializes (genericPoint_specializes (f y)) a)) =
    Y.presheaf.stalkSpecializes (genericPoint_specializes y) (f.stalkMap y a)
  rw [← CommRingCat.comp_apply (X.presheaf.stalkSpecializes (genericPoint_specializes (f y)))
    (X.presheaf.stalkSpecializes e), X.presheaf.stalkSpecializes_comp]
  exact f.stalkSpecializes_stalkMap_apply (genericPoint Y) y (genericPoint_specializes y) a

/-- Pullback of a global function agrees with pullback on function fields. -/
theorem pullbackFunctionField_appTop {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] (a : Γ(X, ⊤)) :
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
    pullbackFunctionField f (X.germToFunctionField ⊤ a) = Y.germToFunctionField ⊤ (f.appTop a) := by
  let z := genericPoint Y
  change f.stalkMap z (X.presheaf.stalkSpecializes
    (specializes_of_eq (PhilipponGenericDominance.genericPoint_eq_of_dominant f))
      (X.presheaf.germ ⊤ (genericPoint X) trivial a)) = Y.presheaf.germ ⊤ z trivial (f.appTop a)
  rw [X.presheaf.germ_stalkSpecializes_apply]
  exact f.germ_stalkMap_apply ⊤ z trivial a

/-- Principal divisor coefficients are preserved under an unramified
pullback at closed points whose local rings are discrete valuation rings. -/
theorem principalDivisor_pullback_apply {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [NoetherianSpace X] [NoetherianSpace Y]
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType f] [FormallyUnramified f]
    (y : closedPoints Y) (hy : IsClosed ({f y.val} : Set X))
    [IsDiscreteValuationRing (X.presheaf.stalk (f y.val))]
    [IsDiscreteValuationRing (Y.presheaf.stalk y.val)]
    (hxf : Order.coheight (f y.val) = 1) (hyf : Order.coheight y.val = 1)
    (a : Additive X.functionFieldˣ) :
    principalDivisor Y hY ((Units.map (pullbackFunctionField f).toMonoidHom).toAdditive a) y =
      principalDivisor X hX a ⟨f y.val, hy⟩ := by
  rw [principalDivisor_apply Y hY y hyf, principalDivisor_apply X hX ⟨f y.val, hy⟩ hxf]
  exact PhilipponDiscreteValuationDivisor.order_map_of_formallyUnramified
    (X.presheaf.stalk (f y.val)) X.functionField (f.stalkMap y.val).hom
    (pullbackFunctionField f) (pullbackFunctionField_algebraMap f y.val)
    (LocallyOfFiniteType.stalkMap f y.val) (FormallyUnramified.stalkMap f y.val) a

/-- At a DVR point, order zero characterizes rational units that are
represented by an invertible regular function near the point. -/
theorem order_eq_zero_iff_exists_unit_on_open (X : Scheme.{u}) [IsIntegral X]
    (z : X) [IsDiscreteValuationRing (X.presheaf.stalk z)] (a : Additive X.functionFieldˣ) :
    PhilipponDiscreteValuationDivisor.order (X.presheaf.stalk z) X.functionField a = 0 ↔
      ∃ (U : X.Opens) (_ : z ∈ U) (_ : Nonempty U) (b : Γ(X, U)),
        IsUnit b ∧ X.germToFunctionField U b = (a.toMul : X.functionField) := by
  let R := X.presheaf.stalk z
  let K := X.functionField
  have hExact := PhilipponDiscreteValuationDivisor.exact_order R K a
  constructor
  · intro h
    obtain ⟨c, hc⟩ := hExact.mp h
    obtain ⟨U, hzU, b, hb⟩ := X.presheaf.exists_germ_eq (c.toMul : R)
    let V := X.basicOpen b
    have hzV : z ∈ V := by
      rw [X.mem_basicOpen b z hzU, hb]
      exact c.toMul.isUnit
    let : Nonempty V := ⟨⟨z, hzV⟩⟩
    let b' := X.presheaf.map (X.basicOpen_le b).hom.op b
    refine ⟨V, hzV, inferInstance, b', X.toRingedSpace.isUnit_res_basicOpen b, ?_⟩
    rw [← X.algebraMap_germ_eq_germToFunctionField hzV,
      X.presheaf.germ_res_apply (X.basicOpen_le b).hom z hzV, hb]
    exact congrArg (fun d : Additive Kˣ => (d.toMul : K)) hc
  · rintro ⟨U, hz, hU, b, hunit, hb⟩
    let : Nonempty U := hU
    let c := Units.map (X.presheaf.germ U z hz).hom.toMonoidHom hunit.unit
    refine hExact.mpr ⟨Additive.ofMul c, Units.ext ?_⟩
    change algebraMap R K ((X.presheaf.germ U z hz) (hunit.unit : Γ(X, U))) = (a.toMul : K)
    rw [IsUnit.unit_spec, X.algebraMap_germ_eq_germToFunctionField hz, hb]

local instance (X : Scheme.{u}) [IsIntegral X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨genericPoint X, trivial⟩⟩

/-- Invertible rational functions represented by regular units near every
point glue to a single global regular unit. -/
theorem exists_global_unit_of_locally_represented (X : Scheme.{u}) [IsIntegral X]
    (a : X.functionFieldˣ) (h : ∀ z : X,
      ∃ (U : X.Opens) (_ : z ∈ U) (_ : Nonempty U) (b : Γ(X, U)),
        IsUnit b ∧ X.germToFunctionField U b = (a : X.functionField)) :
    ∃ (b : Γ(X, ⊤)), IsUnit b ∧ X.germToFunctionField ⊤ b = (a : X.functionField) := by
  choose U hm hnp b hunit heq using h
  let : ∀ z : X, Nonempty (U z) := hnp
  let i (z : X) : U z ⟶ ⊤ := homOfLE le_top
  have hcover : (⊤ : X.Opens) ≤ iSup U := fun z _ => Opens.mem_iSup.mpr ⟨z, hm z⟩
  have hc : TopCat.Presheaf.IsCompatible X.presheaf U b := by
    intro x y
    apply TopCat.Presheaf.section_ext X.sheaf (U x ⊓ U y)
    intro z hz
    have hx : z ∈ U x := hz.1
    have hy : z ∈ U y := hz.2
    change X.presheaf.germ (U x ⊓ U y) z hz (X.presheaf.map ((U x).infLELeft (U y)).op (b x)) =
      X.presheaf.germ (U x ⊓ U y) z hz (X.presheaf.map ((U x).infLERight (U y)).op (b y))
    rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
    apply IsFractionRing.injective (X.presheaf.stalk z) X.functionField
    rw [X.algebraMap_germ_eq_germToFunctionField hx, X.algebraMap_germ_eq_germToFunctionField hy,
      heq x, heq y]
  obtain ⟨c, hc, _⟩ := X.sheaf.existsUnique_gluing' U ⊤ i hcover b hc
  let d : Γ(X, ⊤) := c
  have hd (z : X) : X.presheaf.map (i z).op d = b z := hc z
  refine ⟨d, X.toRingedSpace.isUnit_of_isUnit_germ ⊤ d (fun z hz => ?_), ?_⟩
  · change IsUnit (X.presheaf.germ ⊤ z hz d)
    rw [← X.presheaf.germ_res_apply (i z) z (hm z), hd z]
    exact (hunit z).map (X.presheaf.germ (U z) z (hm z)).hom
  · let z := genericPoint X
    calc
      X.germToFunctionField ⊤ d = X.germToFunctionField (U z) (X.presheaf.map (i z).op d) :=
        (X.presheaf.germ_res_apply (i z) z (hm z) d).symm
      _ = (a : X.functionField) := by rw [hd z, heq z]

/-- Global regular units embed into the rational units. -/
noncomputable def includeGlobalUnits (X : Scheme.{u}) [IsIntegral X] :
    Additive (Γ(X, ⊤)ˣ) →+ Additive X.functionFieldˣ :=
  (Units.map (X.germToFunctionField ⊤).hom.toMonoidHom).toAdditive

theorem injective_includeGlobalUnits (X : Scheme.{u}) [IsIntegral X] :
    Function.Injective (includeGlobalUnits X) :=
  Units.map_injective (X.germToFunctionField_injective ⊤)

/-- The kernel of the principal divisor on an integral Noetherian curve
with DVR local rings at its closed points is the group of global units. -/
theorem exact_principalDivisor (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    [NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1)
    (hDVR : ∀ z : X, z ≠ genericPoint X → IsDiscreteValuationRing (X.presheaf.stalk z)) :
    Function.Exact (includeGlobalUnits X) (principalDivisor X hX) := by
  intro a
  constructor
  · intro ha
    have hlocal (z : X) : ∃ (U : X.Opens) (_ : z ∈ U) (_ : Nonempty U) (b : Γ(X, U)),
        IsUnit b ∧ X.germToFunctionField U b = (a.toMul : X.functionField) := by
      by_cases hz : z = genericPoint X
      · subst z
        obtain ⟨U, _, b, hU, hb, hu⟩ := exists_isUnit_germ_eq X _ a.toMul.ne_zero
        let : Nonempty U := hU
        exact ⟨U, ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hU),
          hU, b, hu, hb⟩
      · let x : closedPoints X := ⟨z, isClosed_singleton_of_ne_genericPoint hX hz⟩
        let : IsDiscreteValuationRing (X.presheaf.stalk z) := hDVR z hz
        apply (order_eq_zero_iff_exists_unit_on_open X z a).mp
        rw [← principalDivisor_apply X hX x (coheight_eq_one_of_ne_genericPoint hX hz), ha]
        rfl
    obtain ⟨b, hu, hb⟩ := exists_global_unit_of_locally_represented X a.toMul hlocal
    refine ⟨Additive.ofMul hu.unit, Units.ext ?_⟩
    change X.germToFunctionField ⊤ (hu.unit : Γ(X, ⊤)) = (a.toMul : X.functionField)
    rwa [IsUnit.unit_spec]
  · rintro ⟨b, rfl⟩
    ext z
    exact X.ord_of_isUnit b.toMul.isUnit (show z.val ∈ (⊤ : X.Opens) from trivial)

private theorem discreteValuationRing_of_regular {X : Scheme.{u}} [IsIntegral X]
    (hX : topologicalKrullDim X ≤ 1) (z : X) (hz : z ≠ genericPoint X)
    (hreg : IsRegularLocalRing (X.presheaf.stalk z)) :
    IsDiscreteValuationRing (X.presheaf.stalk z) := by
  let : IsRegularLocalRing (X.presheaf.stalk z) := hreg
  apply IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp
  have h := (IsRegularLocalRing.iff_finrank_cotangentSpace (X.presheaf.stalk z)).mp hreg
  rw [ringKrullDim_stalk_eq_coheight, coheight_eq_one_of_ne_genericPoint hX hz] at h
  exact_mod_cast h

/-- The divisor sequence is exact at the rational units on a regular
integral Noetherian curve. -/
theorem exact_principalDivisor_of_regular (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    [NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1)
    (hreg : ∀ z : X, IsRegularLocalRing (X.presheaf.stalk z)) :
    Function.Exact (includeGlobalUnits X) (principalDivisor X hX) :=
  exact_principalDivisor X hX (fun z hz => discreteValuationRing_of_regular hX z hz (hreg z))

private theorem genericPoint_not_closed_of_dim_one {X : Scheme.{u}} [IsIntegral X]
    (hX : topologicalKrullDim X = 1) : ¬ IsClosed ({genericPoint X} : Set X) := by
  intro h
  have he : ({genericPoint X} : Set X) = Set.univ := h.closure_eq.symm.trans (genericPoint_closure X)
  let : Subsingleton X := Set.subsingleton_univ_iff.mp (he ▸ Set.subsingleton_singleton)
  have hd := topologicalKrullDim_zero_of_discreteTopology X
  rw [hX] at hd
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) hd

/-- Principal divisor coefficients are unchanged by pullback along an
unramified dominant morphism of regular integral curves. -/
theorem principalDivisor_pullback_apply_of_regular {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [NoetherianSpace X] [NoetherianSpace Y]
    (hX : topologicalKrullDim X = 1) (hY : topologicalKrullDim Y = 1)
    (hrX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (hrY : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType f] [FormallyUnramified f]
    (y : closedPoints Y) (hy : IsClosed ({f y.val} : Set X)) (a : Additive X.functionFieldˣ) :
    principalDivisor Y hY.le ((Units.map (pullbackFunctionField f).toMonoidHom).toAdditive a) y =
      principalDivisor X hX.le a ⟨f y.val, hy⟩ := by
  have hy' : y.val ≠ genericPoint Y := fun e => genericPoint_not_closed_of_dim_one hY (e ▸ y.property)
  have hf' : f y.val ≠ genericPoint X := fun e => genericPoint_not_closed_of_dim_one hX (e ▸ hy)
  let : IsDiscreteValuationRing (X.presheaf.stalk (f y.val)) :=
    discreteValuationRing_of_regular hX.le (f y.val) hf' (hrX _)
  let : IsDiscreteValuationRing (Y.presheaf.stalk y.val) :=
    discreteValuationRing_of_regular hY.le y.val hy' (hrY _)
  exact principalDivisor_pullback_apply hX.le hY.le f y hy
    (coheight_eq_one_of_ne_genericPoint hX.le hf') (coheight_eq_one_of_ne_genericPoint hY.le hy') a

/-- Every divisor on a regular integral Noetherian curve of dimension one
is principal in a neighborhood of each point. -/
theorem exists_principalDivisor_eq_on_open (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    [NoetherianSpace X] (hX : topologicalKrullDim X = 1)
    (hreg : ∀ z : X, IsRegularLocalRing (X.presheaf.stalk z)) (d : closedPoints X →₀ ℤ) (z : X) :
    ∃ (a : Additive X.functionFieldˣ) (U : X.Opens), z ∈ U ∧
      ∀ x : closedPoints X, x.val ∈ U → principalDivisor X hX.le a x = d x := by
  classical
  have hgeneric := genericPoint_not_closed_of_dim_one hX
  have hchoose : ∃ a : Additive X.functionFieldˣ, ∀ x : closedPoints X, x.val = z →
      principalDivisor X hX.le a x = d x := by
    by_cases hz : IsClosed ({z} : Set X)
    · have hzne : z ≠ genericPoint X := fun e => hgeneric (e ▸ hz)
      let x : closedPoints X := ⟨z, hz⟩
      let : IsDiscreteValuationRing (X.presheaf.stalk z) :=
        discreteValuationRing_of_regular hX.le z hzne (hreg z)
      obtain ⟨a, ha⟩ := PhilipponDiscreteValuationDivisor.surjective_order
        (X.presheaf.stalk z) X.functionField (d x)
      refine ⟨a, fun y hy => ?_⟩
      rw [show y = x from Subtype.ext hy, principalDivisor_apply X hX.le x
        (coheight_eq_one_of_ne_genericPoint hX.le hzne), ha]
    · exact ⟨0, fun x hx => (hz (hx ▸ x.property)).elim⟩
  obtain ⟨a, ha⟩ := hchoose
  let e := principalDivisor X hX.le a - d
  let S : Set X := ⋃ x ∈ e.support, {x.val}
  have hS : IsClosed S := isClosed_biUnion_finset (fun x _ => x.property)
  have hm (w : X) : w ∈ S ↔ ∃ x : closedPoints X, x ∈ e.support ∧ w = x.val := by
    simp [S]
  refine ⟨a, ⟨Sᶜ, hS.isOpen_compl⟩, ?_, ?_⟩
  · intro hz
    obtain ⟨x, hx, hxz⟩ := (hm z).mp hz
    exact (Finsupp.mem_support_iff.mp hx) (sub_eq_zero.mpr (ha x hxz.symm))
  · intro x hx
    by_contra hne
    have hmem : x ∈ e.support := Finsupp.mem_support_iff.mpr (sub_ne_zero.mpr hne)
    exact hx ((hm x.val).mpr ⟨x, hmem, rfl⟩)

end PhilipponCurvePrincipalDivisor
end


section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u

namespace PhilipponAlterationProjection

/-- A preimmersion into a field spectrum has reduced source, including the empty source. -/
lemma isReduced_of_preimmersion_to_field
    (K : Type u) [Field K] {Z : Scheme.{u}}
    (f : Z ⟶ Spec (.of K)) [IsPreimmersion f] : IsReduced Z := by
  haveI (z : Z) : _root_.IsReduced (Z.presheaf.stalk z) := by
    have hfield : IsField ((Spec (.of K)).presheaf.stalk (f z)) :=
      isField_stalk_of_closure_mem_irreducibleComponents (Spec (.of K)) (f z) (by
        rw [Subsingleton.elim (f z) (genericPoint (Spec (.of K)))]
        simp only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff]
        exact genericPoint_spec (Spec (.of K)))
    letI : Field ((Spec (.of K)).presheaf.stalk (f z)) := hfield.toField
    let e := RingEquiv.ofBijective (f.stalkMap z).hom
      ⟨(f.stalkMap z).hom.injective, f.stalkMap_surjective z⟩
    exact isReduced_of_injective e.symm e.symm.injective
  exact isReduced_of_isReduced_stalk Z

/-- Preimmersions have geometrically reduced fibres. -/
lemma geometricallyReduced_of_preimmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsPreimmersion f] : GeometricallyReduced f := by
  constructor
  intro K _ y Z fst snd h
  haveI : IsPreimmersion snd :=
    MorphismProperty.of_isPullback h (inferInstance : IsPreimmersion f)
  exact isReduced_of_preimmersion_to_field K snd

/-- The canonical map from a local spectrum is flat. -/
lemma flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx]
  dsimp only [IsAffineOpen.fromSpecStalk]
  haveI : Flat (Spec.map (X.presheaf.germ U x hx)) := by
    apply Flat.SpecMap_iff.mpr
    letI : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
    letI := hU.isLocalization_stalk ⟨x, hx⟩
    change (algebraMap Γ(X, U) (X.presheaf.stalk x)).Flat
    exact RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
  infer_instance

/-- The generic-point residue-field inclusion into an integral scheme is flat. -/
lemma flat_fromSpecResidueField_genericPoint (Y : Scheme.{u}) [IsIntegral Y] :
    Flat (Y.fromSpecResidueField (genericPoint Y)) := by
  have hbij : Function.Bijective (Y.residue (genericPoint Y)) :=
    ⟨(Y.residue (genericPoint Y)).hom.injective, Y.residue_surjective _⟩
  letI : IsIso (Y.residue (genericPoint Y)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  haveI := flat_fromSpecStalk Y (genericPoint Y)
  dsimp only [Scheme.fromSpecResidueField]
  infer_instance

/-- The generic fibre of a morphism between integral schemes is reduced. -/
lemma isReduced_genericFiber
    {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
    (f : X ⟶ Y) : IsReduced (f.fiber (genericPoint Y)) := by
  letI : Flat (Y.fromSpecResidueField (genericPoint Y)) := flat_fromSpecResidueField_genericPoint Y
  letI : GeometricallyReduced (Y.fromSpecResidueField (genericPoint Y)) :=
    geometricallyReduced_of_preimmersion (Y.fromSpecResidueField (genericPoint Y))
  haveI : Flat (f.fiberι (genericPoint Y)) := by
    dsimp only [Scheme.Hom.fiberι]
    exact MorphismProperty.pullback_fst f (Y.fromSpecResidueField (genericPoint Y))
      (flat_fromSpecResidueField_genericPoint Y)
  haveI : GeometricallyReduced (f.fiberι (genericPoint Y)) := by
    dsimp only [Scheme.Hom.fiberι]
    exact MorphismProperty.pullback_fst f (Y.fromSpecResidueField (genericPoint Y))
      (geometricallyReduced_of_preimmersion (Y.fromSpecResidueField (genericPoint Y)))
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian
    (f.fiberι (genericPoint Y))

/-- A dominant morphism maps the generic point of an integral source to that of its target. -/
lemma genericPoint_eq_of_dominant
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  have hg : IsGenericPoint (f (genericPoint X)) (Set.univ : Set Y) := by
    simpa only [Set.image_univ, f.denseRange.closure_range] using h
  exact hg.eq (genericPoint_spec Y)

/-- The generic fibre of a dominant morphism of integral schemes is irreducible. -/
lemma irreducibleSpace_genericFiber
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] : IrreducibleSpace (f.fiber (genericPoint Y)) := by
  let z : f.fiber (genericPoint Y) :=
    (f.fiberHomeo (genericPoint Y)).symm
      ⟨genericPoint X, genericPoint_eq_of_dominant f⟩
  have hz : f.fiberι (genericPoint Y) z = genericPoint X :=
    f.fiberι_fiberHomeo_symm (genericPoint Y) _
  have hgen : IsGenericPoint z (Set.univ : Set (f.fiber (genericPoint Y))) := by
    rw [isGenericPoint_iff_specializes]
    intro w
    simp only [Set.mem_univ, iff_true]
    apply (f.fiberι (genericPoint Y)).isEmbedding.isInducing.specializes_iff.mp
    rw [hz]
    exact genericPoint_specializes _
  exact (irreducibleSpace_def _).mpr hgen.isIrreducible

/-- The generic fibre of a dominant morphism of integral schemes is integral. -/
lemma isIntegral_genericFiber
    {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] : IsIntegral (f.fiber (genericPoint Y)) := by
  letI := isReduced_genericFiber f
  letI := irreducibleSpace_genericFiber f
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end PhilipponAlterationProjection
end


section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u

namespace PhilipponAlterationProjection

/-- A flat preimmersion induces isomorphisms on local rings. -/
lemma isIso_stalkMap_of_flat_preimmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [IsPreimmersion f] (x : X) :
    IsIso (f.stalkMap x) := by
  letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap f x) (f.toLRSHom.prop x)
  have hff : RingHom.FaithfullyFlat (f.stalkMap x).hom := this
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ⟨hff.injective, f.stalkMap_surjective x⟩

/-- The generic-fibre inclusion preserves all local rings. -/
lemma isIso_stalkMap_genericFiber
    {X Y : Scheme.{u}} [IsIntegral Y] (f : X ⟶ Y)
    (x : f.fiber (genericPoint Y)) : IsIso ((f.fiberι (genericPoint Y)).stalkMap x) := by
  haveI : Flat (f.fiberι (genericPoint Y)) :=
    MorphismProperty.pullback_fst f (Y.fromSpecResidueField (genericPoint Y))
      (flat_fromSpecResidueField_genericPoint Y)
  exact isIso_stalkMap_of_flat_preimmersion (f.fiberι (genericPoint Y)) x

/-- Normal local rings are retained in the generic fibre. -/
lemma integrallyClosed_stalk_genericFiber
    {X Y : Scheme.{u}} [IsIntegral Y] (f : X ⟶ Y)
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (z : f.fiber (genericPoint Y)) :
    IsIntegrallyClosed ((f.fiber (genericPoint Y)).presheaf.stalk z) := by
  letI := hnormal (f.fiberι (genericPoint Y) z)
  letI : IsIso ((f.fiberι (genericPoint Y)).stalkMap z) := isIso_stalkMap_genericFiber f z
  exact IsIntegrallyClosed.of_equiv
    (asIso ((f.fiberι (genericPoint Y)).stalkMap z)).commRingCatIsoToRingEquiv

end PhilipponAlterationProjection
end


section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
noncomputable section
namespace PhilipponAlterationProjection

abbrev residueAlgebra {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (x : X) : Algebra K (X.residueField x) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫
    X.presheaf.germ ⊤ x trivial ≫ X.residue x).hom.toAlgebra

lemma preimage_residue_comp {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (x : X) :
    Spec.preimage (X.fromSpecResidueField x ≫ f) =
      (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫
        X.presheaf.germ ⊤ x trivial ≫ X.residue x := by
  apply Spec.map_injective
  rw [Spec.map_preimage]
  apply ext_of_isAffine
  simp only [Scheme.fromSpecResidueField, Scheme.Hom.comp_appTop,
    Scheme.fromSpecStalk_appTop]
  have ht : (Spec.map (Scheme.ΓSpecIso (.of K)).inv).appTop =
      (Scheme.ΓSpecIso Γ(Spec (.of K), ⊤)).inv := by
    apply (cancel_epi (Scheme.ΓSpecIso (.of K)).inv).mp
    exact (Scheme.ΓSpecIso_inv_naturality (Scheme.ΓSpecIso (.of K)).inv).symm
  simp
  simp only [Scheme.Hom.appTop] at ht ⊢
  rw [ht]

lemma residue_tower {K : Type u} [Field K] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Spec (.of K)) (x : X) :
    letI := residueAlgebra g (f x)
    letI := residueAlgebra (f ≫ g) x
    letI := (f.residueFieldMap x).hom.toAlgebra
    IsScalarTower K (Y.residueField (f x)) (X.residueField x) := by
  letI := residueAlgebra g (f x)
  letI := residueAlgebra (f ≫ g) x
  letI := (f.residueFieldMap x).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  simp only [RingHom.algebraMap_toAlgebra]
  have h := congrArg Spec.preimage
    (congrArg (fun a => a ≫ g)
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x))
  simp only [Category.assoc, Spec.preimage_comp, Spec.preimage_map,
    preimage_residue_comp] at h
  exact congrArg CommRingCat.Hom.hom h.symm

lemma isIso_residueFieldMap_of_isPreimmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsPreimmersion f] (x : X) : IsIso (f.residueFieldMap x) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(f.residueFieldMap x).hom.injective, ?_⟩
  intro z
  obtain ⟨a, ha⟩ := X.residue_surjective x z
  obtain ⟨b, hb⟩ := f.stalkMap_surjective x a
  refine ⟨Y.residue (f x) b, ?_⟩
  have h := congrArg (fun t : Y.presheaf.stalk (f x) ⟶ X.residueField x => t b)
    (Scheme.residue_residueFieldMap f x)
  simpa [hb, ha] using h


lemma dimension_eq_of_open_immersion {K : Type u} [Field K]
    {U W : Scheme.{u}} [IsIntegral U] [IsIntegral W]
    (f : U ⟶ W) [IsOpenImmersion f]
    (d : W ⟶ Spec (.of K)) [LocallyOfFiniteType d] :
    topologicalKrullDim U = topologicalKrullDim W := by
  let u := genericPoint U
  let L := W.residueField (f u)
  let E := U.residueField u
  letI : Algebra K L := residueAlgebra d (f u)
  letI : Algebra K E := residueAlgebra (f ≫ d) u
  letI : Algebra L E := (f.residueFieldMap u).hom.toAlgebra
  letI : IsScalarTower K L E := residue_tower f d u
  letI : IsIso (f.residueFieldMap u) := isIso_residueFieldMap_of_isPreimmersion f u
  let e : L ≃ₐ[K] E := AlgEquiv.ofBijective (IsScalarTower.toAlgHom K L E)
    (ConcreteCategory.bijective_of_isIso (f.residueFieldMap u))
  have he : Algebra.trdeg K L = Algebra.trdeg K E := e.trdeg_eq
  have hW := toENat_trdeg_residueField_eq_topologicalKrullDim_closure d (f u)
  have hU := toENat_trdeg_residueField_eq_topologicalKrullDim_closure (f ≫ d) u
  have hgen : f u = genericPoint W := genericPoint_eq_of_isOpenImmersion f
  have hclW : closure ({f u} : Set W) = Set.univ := by rw [hgen]; exact genericPoint_spec W
  have hclU : closure ({u} : Set U) = Set.univ := genericPoint_spec U
  have hdW : topologicalKrullDim W = topologicalKrullDim (closure ({f u} : Set W)) := by
    rw [hclW]
    exact (IsHomeomorph.topologicalKrullDim_eq (Homeomorph.Set.univ W)
      (Homeomorph.Set.univ W).isHomeomorph).symm
  have hdU : topologicalKrullDim U = topologicalKrullDim (closure ({u} : Set U)) := by
    rw [hclU]
    exact (IsHomeomorph.topologicalKrullDim_eq (Homeomorph.Set.univ U)
      (Homeomorph.Set.univ U).isHomeomorph).symm
  rw [hdU, hdW, ← hU, ← hW]
  change (Cardinal.toENat (Algebra.trdeg K E) : WithBot ℕ∞) =
    (Cardinal.toENat (Algebra.trdeg K L) : WithBot ℕ∞)
  rw [he]

lemma dimension_eq_card_of_function_field_basis {K : Type u} [Field K]
    {X : Scheme.{u}} [IsIntegral X]
    (π : X ⟶ Spec (.of K)) [LocallyOfFiniteType π] (S : Finset X.functionField)
    (hS : letI : Algebra K X.functionField :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫
        X.presheaf.germ ⊤ (genericPoint X) trivial).hom.toAlgebra
      IsTranscendenceBasis K ((↑) : S → X.functionField)) :
    topologicalKrullDim X = (Fintype.card S : WithBot ℕ∞) := by
  letI : Algebra K X.functionField :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫
      X.presheaf.germ ⊤ (genericPoint X) trivial).hom.toAlgebra
  let L := X.residueField (genericPoint X)
  letI : Algebra K L := residueAlgebra π (genericPoint X)
  letI : Algebra X.functionField L := (X.residue (genericPoint X)).hom.toAlgebra
  letI : IsScalarTower K X.functionField L := by
    apply IsScalarTower.of_algebraMap_eq'
    rfl
  have hbij : Function.Bijective (X.residue (genericPoint X)) :=
    ⟨(X.residue (genericPoint X)).hom.injective, X.residue_surjective _⟩
  let e : X.functionField ≃ₐ[K] L :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom K X.functionField L) hbij
  have he : Algebra.trdeg K X.functionField = Algebra.trdeg K L := e.trdeg_eq
  have hd := toENat_trdeg_residueField_eq_topologicalKrullDim_closure π (genericPoint X)
  have hcl : closure ({genericPoint X} : Set X) = Set.univ := genericPoint_spec X
  have hdim : topologicalKrullDim X = topologicalKrullDim (closure ({genericPoint X} : Set X)) := by
    rw [hcl]
    exact (IsHomeomorph.topologicalKrullDim_eq (Homeomorph.Set.univ X)
      (Homeomorph.Set.univ X).isHomeomorph).symm
  rw [hdim, ← hd]
  change (Cardinal.toENat (Algebra.trdeg K L) : WithBot ℕ∞) = _
  rw [← he, ← hS.cardinalMk_eq_trdeg]
  simp

end PhilipponAlterationProjection
end

end


section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
noncomputable section

namespace PhilipponAlterationProjection

lemma isDominant_genericFiberι
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] : IsDominant (f.fiberι (genericPoint Y)) := by
  constructor
  rw [denseRange_iff_closure_range]
  have hmem : genericPoint X ∈ Set.range (f.fiberι (genericPoint Y)) := by
    refine ⟨(f.fiberHomeo (genericPoint Y)).symm
      ⟨genericPoint X, genericPoint_eq_of_dominant f⟩, ?_⟩
    exact f.fiberι_fiberHomeo_symm _ _
  have hsub : ({genericPoint X} : Set X) ⊆ Set.range (f.fiberι (genericPoint Y)) :=
    Set.singleton_subset_iff.mpr hmem
  have hcl : closure ({genericPoint X} : Set X) = Set.univ := genericPoint_spec X
  apply Set.eq_univ_of_forall
  intro x
  exact closure_mono hsub (hcl.symm ▸ Set.mem_univ x)

lemma residue_base_tower {K F : Type u} [Field K] [Field F] [Algebra K F]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of F)) (x : X) :
    letI := residueAlgebra s x
    letI := residueAlgebra (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K F))) x
    IsScalarTower K F (X.residueField x) := by
  letI := residueAlgebra s x
  letI := residueAlgebra (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K F))) x
  apply IsScalarTower.of_algebraMap_eq'
  simp only [RingHom.algebraMap_toAlgebra]
  have h := Spec.preimage_comp (X.fromSpecResidueField x ≫ s)
    (Spec.map (CommRingCat.ofHom (algebraMap K F)))
  rw [Spec.preimage_map] at h
  simp only [Category.assoc, preimage_residue_comp] at h
  exact congrArg CommRingCat.Hom.hom h

lemma dimension_eq_trdeg_of_genericPoint {K : Type u} [Field K]
    {X : Scheme.{u}} [IsIntegral X] (c : X ⟶ Spec (.of K)) [LocallyOfFiniteType c]
    (x : X) (hx : x = genericPoint X) :
    letI := residueAlgebra c x
    topologicalKrullDim X = (Cardinal.toENat (Algebra.trdeg K (X.residueField x)) : WithBot ℕ∞) := by
  letI := residueAlgebra c x
  have h := toENat_trdeg_residueField_eq_topologicalKrullDim_closure c x
  have hcl : closure ({x} : Set X) = Set.univ := by rw [hx]; exact genericPoint_spec X
  have hd : topologicalKrullDim X = topologicalKrullDim (closure ({x} : Set X)) := by
    rw [hcl]
    exact (IsHomeomorph.topologicalKrullDim_eq (Homeomorph.Set.univ X)
      (Homeomorph.Set.univ X).isHomeomorph).symm
  exact hd.trans h.symm

/-- Dimensions add along the actual generic fibre, with the structure-field maps retained. -/
theorem dimension_eq_add_genericFiber
    (K : Type u) [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (c : Y ⟶ Spec (.of K)) [LocallyOfFiniteType c]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDominant f] :
    topologicalKrullDim X = topologicalKrullDim Y +
      topologicalKrullDim (f.fiber (genericPoint Y)) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f ≫ c)
  let η := genericPoint Y
  let F := Y.residueField η
  let C := f.fiber η
  let s : C ⟶ Spec F := f.fiberToSpecResidueField η
  let t : C ⟶ X := f.fiberι η
  letI : IsIntegral C := isIntegral_genericFiber f
  letI : IsDominant t := isDominant_genericFiberι f
  let u := genericPoint C
  let z := t u
  let E := C.residueField u
  let L := X.residueField z
  letI : Algebra K F := residueAlgebra c η
  letI : Algebra F E := residueAlgebra s u
  letI : Algebra K E := residueAlgebra (t ≫ (f ≫ c)) u
  letI : Algebra K L := residueAlgebra (f ≫ c) z
  letI : Algebra L E := (t.residueFieldMap u).hom.toAlgebra
  letI : IsScalarTower K L E := residue_tower t (f ≫ c) u
  have hbase : t ≫ (f ≫ c) = s ≫ Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
    change f.fiberι η ≫ (f ≫ c) =
      f.fiberToSpecResidueField η ≫ Spec.map
        ((Scheme.ΓSpecIso (.of K)).inv ≫ c.appTop ≫
          Y.presheaf.germ ⊤ η trivial ≫ Y.residue η)
    rw [← preimage_residue_comp, Spec.map_preimage, ← Category.assoc, f.fiber_fac]
    exact Category.assoc _ _ _
  letI : IsScalarTower K F E := by
    apply IsScalarTower.of_algebraMap_eq'
    have hmap : (algebraMap F E).comp (algebraMap K F) =
        (residueAlgebra (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K F))) u).algebraMap := by
      letI : Algebra K E := residueAlgebra
        (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K F))) u
      letI : IsScalarTower K F E := residue_base_tower (K := K) (F := F) s u
      exact (IsScalarTower.algebraMap_eq K F E).symm
    exact (hmap.trans (congrArg (fun a => (residueAlgebra a u).algebraMap) hbase.symm)).symm
  letI : IsIso (t.residueFieldMap u) := isIso_residueFieldMap_of_isPreimmersion t u
  let e : L ≃ₐ[K] E := AlgEquiv.ofBijective (IsScalarTower.toAlgHom K L E)
    (ConcreteCategory.bijective_of_isIso (t.residueFieldMap u))
  have he : Algebra.trdeg K L = Algebra.trdeg K E := e.trdeg_eq
  letI : LocallyOfFiniteType s := MorphismProperty.pullback_snd f
    (Y.fromSpecResidueField η) (inferInstance : LocallyOfFiniteType f)
  have hX := dimension_eq_trdeg_of_genericPoint (f ≫ c) z (genericPoint_eq_of_dominant t)
  have hY := dimension_eq_trdeg_of_genericPoint c η rfl
  have hC := dimension_eq_trdeg_of_genericPoint (K := F) s u rfl
  rw [hX, hY, hC]
  change (Cardinal.toENat (Algebra.trdeg K L) : WithBot ℕ∞) =
    (Cardinal.toENat (Algebra.trdeg K F) : WithBot ℕ∞) +
      (Cardinal.toENat (Algebra.trdeg F E) : WithBot ℕ∞)
  rw [he, ← trdeg_add_eq K F (A := E)]
  simp only [map_add, WithBot.coe_add]

end PhilipponAlterationProjection
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open PhilipponCurvePrincipalDivisor (includeGlobalUnits principalDivisor pullbackFunctionField)

namespace PhilipponEtaleChartDivisor

universe u

local instance (X : Scheme.{u}) [IsIntegral X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨genericPoint X, trivial⟩⟩

/-- On a dominant integral locally quasi-finite chart, sections over the
generic fiber are the function field, compatibly with restriction from the chart. -/
theorem exists_genericFiberSectionsEquiv {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] :
    ∃ e : Γ(f.fiber (genericPoint X), ⊤) ≃+* Y.functionField,
      ∀ a : Γ(Y, ⊤), e ((f.fiberι (genericPoint X)).appTop a) = Y.germToFunctionField ⊤ a := by
  let T := f.fiber (genericPoint X)
  let j := f.fiberι (genericPoint X)
  let : IsIntegral T := PhilipponAlterationProjection.isIntegral_genericFiber f
  let : IsDominant j := PhilipponAlterationProjection.isDominant_genericFiberι f
  let : DiscreteTopology T := inferInstanceAs (DiscreteTopology (f.fiber (genericPoint X)))
  have hsub : (Set.univ : Set T).Subsingleton :=
    DiscreteTopology.isDiscrete.subsingleton_of_isPreirreducible
      (IrreducibleSpace.isIrreducible_univ T).isPreirreducible
  let : Subsingleton T := Set.subsingleton_univ_iff.mp hsub
  have hs : Function.Surjective (T.germToFunctionField ⊤) := by
    intro b
    obtain ⟨U, hzU, c, hc⟩ := T.presheaf.exists_germ_eq b
    have hU : U = ⊤ := by
      ext z
      rw [Subsingleton.elim z (genericPoint T)]
      exact iff_true_intro hzU
    subst U
    exact ⟨c, hc⟩
  let eΓ := RingEquiv.ofBijective (T.germToFunctionField ⊤).hom
    ⟨T.germToFunctionField_injective ⊤, hs⟩
  let z := genericPoint T
  have hη : j z = genericPoint Y := PhilipponGenericDominance.genericPoint_eq_of_dominant j
  let : IsIso (j.stalkMap z) := PhilipponAlterationProjection.isIso_stalkMap_genericFiber f z
  let e₀ := Y.presheaf.stalkCongr (Inseparable.of_eq hη.symm) ≪≫ asIso (j.stalkMap z)
  let e := e₀.commRingCatIsoToRingEquiv
  refine ⟨eΓ.trans e.symm, fun a => e.injective ?_⟩
  change e (e.symm (eΓ (j.appTop a))) = _
  rw [e.apply_symm_apply]
  change T.germToFunctionField ⊤ (j.appTop a) = j.stalkMap z
    (Y.presheaf.stalkSpecializes (specializes_of_eq hη) (Y.germToFunctionField ⊤ a))
  rw [Y.presheaf.germ_stalkSpecializes_apply]
  exact (j.germ_stalkMap_apply ⊤ z trivial a).symm

/-- The function-field identification of the ring of sections over the generic fiber. -/
noncomputable def genericFiberSectionsEquiv {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] :
    Γ(f.fiber (genericPoint X), ⊤) ≃+* Y.functionField :=
  Classical.choose (exists_genericFiberSectionsEquiv f)

theorem genericFiberSectionsEquiv_appTop {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] (a : Γ(Y, ⊤)) :
    genericFiberSectionsEquiv f ((f.fiberι (genericPoint X)).appTop a) = Y.germToFunctionField ⊤ a :=
  Classical.choose_spec (exists_genericFiberSectionsEquiv f) a

/-- Pullback on the generic fibers of two integral charts agrees with the
function-field map of the chart morphism. Equality is tested on the affine
coordinate ring of the target chart. -/
theorem genericFiberSectionsEquiv_naturality {X Y Z : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
    [IsAffine Z] (f : Y ⟶ X) (b : Z ⟶ X)
    [IsDominant f] [IsDominant b] [LocallyQuasiFinite f] [LocallyQuasiFinite b]
    (g : Y ⟶ Z) [IsDominant g] (k : f.fiber (genericPoint X) ⟶ b.fiber (genericPoint X))
    (hk : k ≫ b.fiberι (genericPoint X) = f.fiberι (genericPoint X) ≫ g)
    (a : Γ(b.fiber (genericPoint X), ⊤)) :
    genericFiberSectionsEquiv f (k.appTop a) = pullbackFunctionField g (genericFiberSectionsEquiv b a) := by
  let eY := genericFiberSectionsEquiv f
  let eZ := genericFiberSectionsEquiv b
  let p := eY.toRingHom.comp (k.appTop.hom.comp eZ.symm.toRingHom)
  have hp : p = pullbackFunctionField g := by
    let : IsFractionRing Γ(Z, ⊤) Z.functionField :=
      functionField_isFractionRing_of_isAffineOpen Z ⊤ (isAffineOpen_top Z)
    apply IsFractionRing.ringHom_ext (A := Γ(Z, ⊤))
    intro c
    have hc : eZ.symm (Z.germToFunctionField ⊤ c) = (b.fiberι (genericPoint X)).appTop c :=
      eZ.symm_apply_eq.mpr (genericFiberSectionsEquiv_appTop b c).symm
    have htop : k.appTop ((b.fiberι (genericPoint X)).appTop c) =
        (f.fiberι (genericPoint X)).appTop (g.appTop c) := by
      change ((b.fiberι (genericPoint X)).appTop ≫ k.appTop) c =
        (g.appTop ≫ (f.fiberι (genericPoint X)).appTop) c
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hk]
    change eY (k.appTop (eZ.symm (Z.germToFunctionField ⊤ c))) =
      pullbackFunctionField g (Z.germToFunctionField ⊤ c)
    rw [hc, htop, PhilipponCurvePrincipalDivisor.pullbackFunctionField_appTop]
    exact genericFiberSectionsEquiv_appTop f (g.appTop c)
  have h := RingHom.congr_fun hp (eZ a)
  change eY (k.appTop (eZ.symm (eZ a))) = _ at h
  rw [eZ.symm_apply_apply] at h
  exact h

/-- Generic-fiber units identified with nonzero rational functions on an integral chart. -/
noncomputable def genericFiberUnitsEquiv {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] :
    Additive (Γ(f.fiber (genericPoint X), ⊤)ˣ) ≃+ Additive Y.functionFieldˣ :=
  (Units.mapEquiv (genericFiberSectionsEquiv f).toMulEquiv).toAdditive

/-- The divisor on an integral chart of a unit on its generic fiber. -/
noncomputable def divisorOnChart {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [NoetherianSpace Y] (hY : topologicalKrullDim Y ≤ 1)
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] :
    Additive (Γ(f.fiber (genericPoint X), ⊤)ˣ) →+ (closedPoints Y →₀ ℤ) :=
  (principalDivisor Y hY).comp (genericFiberUnitsEquiv f).toAddMonoidHom

/-- On a regular integral curve chart, the divisor of a generic-fiber unit
has kernel equal to the regular units and locally realizes every divisor. -/
theorem exact_and_locally_surjective_divisorOnChart {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y] [NoetherianSpace Y]
    (hY : topologicalKrullDim Y = 1) (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] :
    let i := (Units.map (f.fiberι (genericPoint X)).appTop.hom.toMonoidHom).toAdditive
    Function.Injective i ∧ Function.Exact i (divisorOnChart hY.le f) ∧
      ∀ (b : closedPoints Y →₀ ℤ) (y : Y),
        ∃ (a : Additive (Γ(f.fiber (genericPoint X), ⊤)ˣ)) (U : Y.Opens), y ∈ U ∧
          ∀ x : closedPoints Y, x.val ∈ U → divisorOnChart hY.le f a x = b x := by
  let i := (Units.map (f.fiberι (genericPoint X)).appTop.hom.toMonoidHom).toAdditive
  let u := genericFiberUnitsEquiv f
  have hi (a : Additive (Γ(Y, ⊤)ˣ)) : u (i a) = includeGlobalUnits Y a :=
    Units.ext (genericFiberSectionsEquiv_appTop f a.toMul)
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    apply PhilipponCurvePrincipalDivisor.injective_includeGlobalUnits Y
    rw [← hi a, ← hi b, hab]
  · intro a
    change principalDivisor Y hY.le (u a) = 0 ↔ ∃ b, i b = a
    rw [PhilipponCurvePrincipalDivisor.exact_principalDivisor_of_regular Y hY.le hreg]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b, u.injective ((hi b).trans hb)⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b, (hi b).symm⟩
  · intro b y
    obtain ⟨a, U, hy, ha⟩ := PhilipponCurvePrincipalDivisor.exists_principalDivisor_eq_on_open
      Y hY hreg b y
    refine ⟨u.symm a, U, hy, fun x hx => ?_⟩
    change principalDivisor Y hY.le (u (u.symm a)) x = b x
    rw [u.apply_symm_apply]
    exact ha x hx

theorem exists_exact_and_locally_surjective_divisorOnChart {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y] [NoetherianSpace Y]
    (hY : topologicalKrullDim Y = 1) (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] :
    let i := (Units.map (f.fiberι (genericPoint X)).appTop.hom.toMonoidHom).toAdditive
    ∃ d : Additive (Γ(f.fiber (genericPoint X), ⊤)ˣ) →+ (closedPoints Y →₀ ℤ),
      Function.Injective i ∧ Function.Exact i d ∧
        ∀ (b : closedPoints Y →₀ ℤ) (y : Y),
          ∃ (a : Additive (Γ(f.fiber (genericPoint X), ⊤)ˣ)) (U : Y.Opens), y ∈ U ∧
            ∀ x : closedPoints Y, x.val ∈ U → d a x = b x :=
  ⟨divisorOnChart hY.le f, exact_and_locally_surjective_divisorOnChart hY hreg f⟩

end PhilipponEtaleChartDivisor
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponEtaleAcyclicCohomology (globalSections)
open PhilipponEtaleNeighborhoodRestriction (along restrict restrictionIso)
open PhilipponEtaleSmallSite (pullbackAdjunction pullbackSheaves)
open PhilipponEtaleTwoAffineFilteredSections (AffineLifting)

namespace PhilipponEtaleAffineSections

universe u

private abbrev terminal (X : Scheme.{u}) : X.Etale := Scheme.Etale.mk (𝟙 X)

/-- Evaluation at an étale chart, viewed as a functor on abelian sheaves. -/
abbrev sectionsAt {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] :=
  (sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj (op (Scheme.Etale.mk f))

instance {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] : (sectionsAt f).Additive where
  map_add := rfl

/-- Degree-zero étale cohomology is naturally the global sections functor. -/
noncomputable def cohomologyZeroIso (X : Scheme.{u}) :
    Sheaf.functorH X.smallEtaleTopology 0 ≅ globalSections X :=
  NatIso.ofComponents (fun F => (Sheaf.H.equiv₀ F (PhilipponEtaleAcyclicCohomology.isTerminal X)).toAddCommGrpIso)
    (fun a => by
      apply ConcreteCategory.hom_ext
      intro x
      exact (Sheaf.H.equiv₀_naturality _ a x).symm)

/-- Restriction to the site of a chart turns evaluation there into global sections. -/
noncomputable def sectionsAtIso {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] :
    restrict f ⋙ globalSections Y ≅ sectionsAt f := by
  let e : (along f).obj (terminal Y) ≅ Scheme.Etale.mk f :=
    MorphismProperty.Over.isoMk (Iso.refl Y) (Category.id_comp f).symm
  refine NatIso.ofComponents (fun F => F.obj.mapIso e.symm.op) ?_
  intro F G a
  exact (a.hom.naturality (e.symm.op).hom).symm

/-- Affine section lifting implies that evaluation at an affine étale chart
commutes with small filtered colimits of coefficient sheaves. -/
theorem preservesFilteredColimits_sectionsAt (hLift : AffineLifting.{u})
    {X Y : Scheme.{u}} [IsAffine Y] (f : Y ⟶ X) [Etale f] :
    PreservesFilteredColimitsOfSize.{u, u} (sectionsAt f) where
  preserves_filtered_colimits J _ _ := by
    let H := Sheaf.functorH Y.smallEtaleTopology 0
    let : PreservesFilteredColimitsOfSize.{u, u} H :=
      PhilipponEtaleTwoAffineFilteredSections.preservesFilteredColimits_functorH hLift
        ⊤ ⊤ (isAffineOpen_top Y) (isAffineOpen_top Y) (sup_idem _) 0
    let : PreservesColimitsOfShape J (globalSections Y) :=
      preservesColimitsOfShape_of_natIso (cohomologyZeroIso Y)
    let : (pullbackSheaves f).IsLeftAdjoint := (pullbackAdjunction f).isLeftAdjoint
    let : PreservesColimitsOfShape J (restrict f) :=
      preservesColimitsOfShape_of_natIso (restrictionIso f).symm
    exact preservesColimitsOfShape_of_natIso (sectionsAtIso f)

end PhilipponEtaleAffineSections
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

namespace PhilipponEtaleConstantDegreeZero

universe u
variable (X : Scheme.{u}) (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]

private def constantMap : (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of A) ⟶
    (continuousSheaf X A).obj where
  app W := AddCommGrpCat.ofHom
    { toFun := fun a => ContinuousMap.const W.unop.left a
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  naturality := by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro a
    apply ContinuousMap.ext
    intro x
    rfl

private theorem constantMap_locallyInjective :
    Presheaf.IsLocallyInjective X.smallEtaleTopology (constantMap X A) := by
  constructor
  intro W a b hab
  by_cases h : a = b
  · subst b
    rw [Presheaf.equalizerSieve_self_eq_top]
    exact X.smallEtaleTopology.top_mem _
  · have hW : IsEmpty W.unop.left := ⟨fun x => h (congrArg (fun f : C(W.unop.left, A) => f x) hab)⟩
    let V : Fin 0 → X.Etale := fun _ => W.unop
    let r : ∀ i, V i ⟶ W.unop := fun _ => 𝟙 W.unop
    have hcover : Sieve.ofArrows V r ∈ X.smallEtaleTopology W.unop :=
      (Scheme.ofArrows_mem_smallEtaleTopology_iff r).mpr (Set.eq_univ_of_forall fun x => isEmptyElim x)
    apply X.smallEtaleTopology.superset_covering _ hcover
    apply (Sieve.generate_le_iff _ _).mpr
    rintro _ _ ⟨i⟩
    exact Fin.elim0 i

private theorem constantMap_locallySurjective :
    Presheaf.IsLocallySurjective X.smallEtaleTopology (constantMap X A) := by
  constructor
  intro W s
  change C(W.left, A) at s
  let U (a : A) : W.left.Opens := ⟨s ⁻¹' {a}, (isOpen_discrete {a}).preimage s.continuous⟩
  let V (a : A) := Scheme.Etale.mk ((U a).ι ≫ W.hom)
  let r (a : A) : V a ⟶ W := MorphismProperty.Over.homMk (U a).ι rfl
  have hcover : Sieve.ofArrows V r ∈ X.smallEtaleTopology W := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff r).mpr
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨s x, ⟨⟨x, rfl⟩, rfl⟩⟩
  apply X.smallEtaleTopology.superset_covering _ hcover
  apply (Sieve.generate_le_iff _ _).mpr
  rintro _ _ ⟨a⟩
  refine ⟨a, ?_⟩
  apply ContinuousMap.ext
  intro x
  exact x.property.symm

/-- For discrete coefficients, sheafifying constant functions gives the
small étale sheaf of continuous functions. -/
def constantSheafIso : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of A) ≅ continuousSheaf X A := by
  let J := X.smallEtaleTopology
  let G := presheafToSheaf J AddCommGrpCat.{u}
  have h := (J.W_iff_isLocallyBijective (constantMap X A)).mpr
    ⟨constantMap_locallyInjective X A, constantMap_locallySurjective X A⟩
  let : IsIso (G.map (constantMap X A)) := (J.W_iff _).mp h
  exact (asIso (G.map (constantMap X A))).trans (sheafificationIso (continuousSheaf X A)).symm

/-- Under the continuous-function model, the adjunction unit sends a
coefficient to the function with that constant value. -/
theorem homEquiv_constantSheafIso {T : X.Etale} (hT : IsTerminal T) :
    (constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} hT).homEquiv
      (AddCommGrpCat.of A) (continuousSheaf X A) (constantSheafIso X A).hom =
      (constantMap X A).app (op T) := by
  let J := X.smallEtaleTopology
  let P := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of A)
  have h : toSheafify J P ≫ (constantSheafIso X A).hom.hom = constantMap X A := by
    change toSheafify J P ≫ sheafifyMap J (constantMap X A) ≫
      (isoSheafify J (continuousSheaf X A).property).inv = _
    rw [← toSheafify_naturality_assoc, isoSheafify_inv, toSheafify_sheafifyLift, Category.comp_id]
  rw [Adjunction.homEquiv_unit, constantSheafAdj, Adjunction.comp_unit_app]
  change (𝟙 _ ≫ (toSheafify J P).app (op T)) ≫ (constantSheafIso X A).hom.hom.app (op T) = _
  rw [Category.id_comp]
  exact NatTrans.congr_app h (op T)

theorem homEquiv_constantSheafIso_apply {T : X.Etale} (hT : IsTerminal T) (a : A) :
    (constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} hT).homEquiv
      (AddCommGrpCat.of A) (continuousSheaf X A) (constantSheafIso X A).hom a =
      ContinuousMap.const T.left a := by
  rw [homEquiv_constantSheafIso X A hT]
  rfl

/-- Global degree-zero étale cohomology of discrete constant coefficients. -/
def degreeZeroEquiv : ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of A)).H 0 ≃+ C(X, A) := by
  let T := Scheme.Etale.mk (𝟙 X)
  let hT : IsTerminal T := IsTerminal.isTerminalOfObj (Scheme.Etale.forget X) _ Over.mkIdTerminal
  let e := ((sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj (op T)).mapIso
    (constantSheafIso X A)
  exact (Sheaf.H.equiv₀ _ hT).trans e.addCommGroupIsoToAddEquiv

/-- A continuous function to a discrete set is determined by one value
on each irreducible component. -/
theorem finite_degreeZero [NoetherianSpace X] [Finite A] :
    Finite (((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of A)).H 0) := by
  let : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  let choosePoint (Z : irreducibleComponents X) : Z.val :=
    ⟨Z.property.1.nonempty.choose, Z.property.1.nonempty.choose_spec⟩
  let sample (f : C(X, A)) (Z : irreducibleComponents X) := f (choosePoint Z)
  apply Finite.of_injective (sample ∘ degreeZeroEquiv X A)
  apply Function.Injective.comp _ (degreeZeroEquiv X A).injective
  intro f g h
  ext x
  have hx : x ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
  obtain ⟨Z, hZ, hxZ⟩ := Set.mem_sUnion.mp hx
  let i : irreducibleComponents X := ⟨Z, hZ⟩
  have hconst (a : C(X, A)) : a x = a (choosePoint i) :=
    (hZ.1.2.isPreconnected.image a a.continuous.continuousOn).subsingleton
      ⟨x, hxZ, rfl⟩ ⟨choosePoint i, (choosePoint i).property, rfl⟩
  exact (hconst f).trans ((congrFun h i).trans (hconst g).symm)

/-- Finite constant coefficients have finite degree-zero étale cohomology
on every quasi-compact scheme locally of finite type over a field. -/
theorem finite_degreeZero_of_finiteType {K : Type u} [Field K] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of K)) [LocallyOfFiniteType π] [QuasiCompact π]
    (B : Type u) [AddCommGroup B] [Finite B] :
    Finite (((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of B)).H 0) := by
  let : IsNoetherian Y :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π }
  letI : TopologicalSpace B := ⊥
  letI : DiscreteTopology B := ⟨rfl⟩
  exact finite_degreeZero Y B

end PhilipponEtaleConstantDegreeZero
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open PhilipponEtaleBaseChangeComparison (baseChange)
open PhilipponEtaleClosedPushforward (pushforward)

noncomputable section

namespace PhilipponEtaleClosedCohomology

universe u
variable {X Z : Scheme.{u}} (i : Z ⟶ X)

private abbrev terminal (Y : Scheme.{u}) : Y.Etale := Scheme.Etale.mk (𝟙 Y)

private def isTerminal (Y : Scheme.{u}) : IsTerminal (terminal Y) :=
  IsTerminal.isTerminalOfObj (Scheme.Etale.forget Y) _ Over.mkIdTerminal

private def terminalIso : (baseChange i).obj (terminal X) ≅ terminal Z := by
  have : PreservesFiniteLimits (baseChange i) :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback (@Etale) ⊤ i))
  exact (IsTerminal.isTerminalObj (baseChange i) _ (isTerminal X)).uniqueUpToIso (isTerminal Z)

private abbrev constantIntegers (Y : Scheme.{u}) :=
  (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))

private def constantSections (Y : Scheme.{u}) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (constantIntegers Y ⟶ F) ≃ F.obj.obj (op (terminal Y)) :=
  ((constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u} (isTerminal Y)).homEquiv _ _).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _).toEquiv

private theorem constantSections_map {Y : Scheme.{u}} {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    (a : F ⟶ G) (s : constantIntegers Y ⟶ F) :
    constantSections Y G (s ≫ a) = a.hom.app (op (terminal Y)) (constantSections Y F s) := by
  unfold constantSections
  change AddCommGrpCat.uliftZMultiplesAddEquiv _
    ((constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u} (isTerminal Y)).homEquiv _ _ (s ≫ a)) = _
  rw [Adjunction.homEquiv_naturality_right]
  rfl

private def comparisonArrow : constantIntegers X ⟶ (pushforward i).obj (constantIntegers Z) :=
  (constantSections X ((pushforward i).obj (constantIntegers Z))).symm
    ((constantIntegers Z).obj.map (terminalIso i).hom.op
      (constantSections Z (constantIntegers Z) (𝟙 _)))

private theorem comparisonArrow_bijective (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective (fun a : constantIntegers Z ⟶ F => comparisonArrow i ≫ (pushforward i).map a) := by
  let e := constantSections X ((pushforward i).obj F)
  let d := (F.obj.mapIso (terminalIso i).op).addCommGroupIsoToAddEquiv
  let c := constantSections Z F
  have h : (fun a : constantIntegers Z ⟶ F => comparisonArrow i ≫ (pushforward i).map a) =
      e.symm ∘ d ∘ c := by
    funext a
    apply e.injective
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    change constantSections X ((pushforward i).obj F)
        (comparisonArrow i ≫ (pushforward i).map a) = F.obj.map (terminalIso i).hom.op (c a)
    rw [constantSections_map]
    unfold comparisonArrow
    rw [Equiv.apply_symm_apply]
    change a.hom.app _ ((constantIntegers Z).obj.map (terminalIso i).hom.op _) = _
    rw [NatTrans.naturality_apply, ← constantSections_map, Category.id_comp]
  rw [h]
  exact e.symm.bijective.comp (d.bijective.comp c.bijective)

/-- An exact direct image identifies the cohomology on the source with
cohomology of the direct image sheaf. -/
def cohomologyEquivOfExactPushforward [PreservesFiniteColimits (pushforward i)]
    (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    F.H q ≃+ ((pushforward i).obj F).H q := by
  exact AddEquiv.ofBijective
    (PhilipponExtComparison.comparison (pushforward i) (comparisonArrow i) F q)
    (PhilipponExtComparison.comparison_bijective (pushforward i) (comparisonArrow i)
      (comparisonArrow_bijective i) q F)

/-- Direct image along a closed immersion preserves cohomology in every degree. -/
def cohomologyEquiv [IsClosedImmersion i]
    (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    F.H q ≃+ ((pushforward i).obj F).H q := by
  let : PreservesFiniteColimits (pushforward i) :=
    PhilipponEtaleFiniteCohomology.preservesFiniteColimits i
  exact cohomologyEquivOfExactPushforward i F q

end PhilipponEtaleClosedCohomology
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace PhilipponEtaleSepClosedPoint

universe u
variable (K : Type u) [Field K] [IsSepClosed K]

private abbrev X := Spec (CommRingCat.of K)
private abbrev J := (X K).smallEtaleTopology
private abbrev T := Scheme.Etale.mk (𝟙 (X K))

private def terminalWitness : IsTerminal (T K) :=
  IsTerminal.isTerminalOfObj (Scheme.Etale.forget (X K)) _ Over.mkIdTerminal

/-- A covering family of the rational point contains an arrow with a section. -/
theorem covering_eq_top (S : Sieve (T K)) (hS : S ∈ J K (T K)) : S = ⊤ := by
  obtain ⟨U, hOver, hEtale, hle⟩ := (Scheme.mem_smallGrothendieckTopology (T K) S).mp hS
  let : U.Over (X K) := hOver
  let i := U.idx (default : X K)
  obtain ⟨z, hz⟩ := U.covers (default : X K)
  let V := (U.X i).asOverProp (X K) (hEtale i)
  let r : V ⟶ T K := (U.f i).asOverProp (X K)
  obtain ⟨l, hl, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (U.f i) (𝟙 (X K)) z (by
    change U.f i z = (default : X K)
    exact hz)
  have hV : V.hom = r.left := by
    have hw := MorphismProperty.Over.w r
    change r.left ≫ 𝟙 (X K) = V.hom at hw
    exact hw.symm.trans (Category.comp_id r.left)
  let b : T K ⟶ V := MorphismProperty.Over.homMk l (by rw [hV]; exact hl) trivial
  have hb : b ≫ r = 𝟙 (T K) := MorphismProperty.Over.Hom.ext hl
  apply Sieve.id_mem_iff_eq_top.mp
  rw [← hb]
  exact S.downward_closed (hle _ _ ⟨i⟩) b

private theorem eq_of_equalizer_cover (P : (X K).Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    (a b : P.obj (op (T K)))
    (h : Presheaf.equalizerSieve (F := P) a b ∈ J K (T K)) : a = b := by
  have hm := Sieve.id_mem_iff_eq_top.mpr (covering_eq_top K _ h)
  change P.map (𝟙 (T K)).op a = P.map (𝟙 (T K)).op b at hm
  rw [op_id, P.map_id] at hm
  exact hm

/-- All positive étale cohomology groups of a separably closed field vanish. -/
theorem subsingleton_cohomology_succ (F : Sheaf (J K) AddCommGrpCat.{u}) (q : ℕ) :
    Subsingleton (F.H (q + 1)) := by
  let e := PhilipponSheafCohomology.terminalComparison (J K) (terminalWitness K) F (q + 1)
  have h (a : F.H' (q + 1) (T K)) : a = 0 :=
    eq_of_equalizer_cover K _ a 0
      (PhilipponSheafCohomology.cohomologyClass_locally_zero (J K) q F (T K) a)
  exact ⟨fun a b => e.injective ((h (e a)).trans (h (e b)).symm)⟩

/-- The étale cohomology in degree zero of constant coefficients at the
separably closed point is the coefficient group. -/
def cohomologyZeroEquiv (A : AddCommGrpCat.{u}) :
    ((constantSheaf (J K) AddCommGrpCat.{u}).obj A).H 0 ≃+ A := by
  let P := (Functor.const (X K).Etaleᵒᵖ).obj A
  let f := toSheafify (J K) P
  have hf : Function.Bijective (f.app (op (T K))) := by
    constructor
    · intro a b h
      exact eq_of_equalizer_cover K P a b (Presheaf.equalizerSieve_mem (J K) f a b h)
    · intro b
      have hm := Sieve.id_mem_iff_eq_top.mpr
        (covering_eq_top K _ (Presheaf.imageSieve_mem (J K) f b))
      obtain ⟨a, ha⟩ := hm
      change f.app (op (T K)) a = (sheafify (J K) P).map (𝟙 (T K)).op b at ha
      rw [op_id, (sheafify (J K) P).map_id] at ha
      exact ⟨a, ha⟩
  exact (Sheaf.H.equiv₀ _ (terminalWitness K)).trans
    (AddEquiv.ofBijective (f.app (op (T K))).hom hf).symm

theorem finite_constant_cohomology (A : AddCommGrpCat.{u}) [Finite A] (q : ℕ) :
    Finite (((constantSheaf (J K) AddCommGrpCat.{u}).obj A).H q) := by
  cases q with
  | zero => exact Finite.of_injective _ (cohomologyZeroEquiv K A).injective
  | succ q =>
    letI := subsingleton_cohomology_succ K ((constantSheaf (J K) AddCommGrpCat.{u}).obj A) q
    infer_instance

end PhilipponEtaleSepClosedPoint
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PhilipponEtaleClosedPushforward (pushforward)

noncomputable section

namespace PhilipponEtaleFiniteCohomology

universe u

private abbrev Ab (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

/-- A finite morphism identifies the cohomology on its source with
cohomology of the direct image sheaf. -/
def cohomologyEquiv {X Y : Scheme.{u}} (p : Y ⟶ X) [IsFinite p] (F : Ab Y) (q : ℕ) :
    F.H q ≃+ ((pushforward p).obj F).H q := by
  let : PreservesFiniteColimits (pushforward p) := preservesFiniteColimits p
  exact PhilipponEtaleClosedCohomology.cohomologyEquivOfExactPushforward p F q

/-- A finite scheme over a separably closed field has no higher étale
cohomology, for arbitrary abelian coefficients. -/
theorem subsingleton_cohomology_succ {K : Type u} [Field K] [IsSepClosed K]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K)) [IsFinite p] (F : Ab Y) (q : ℕ) :
    Subsingleton (F.H (q + 1)) := by
  let : Subsingleton (((pushforward p).obj F).H (q + 1)) :=
    PhilipponEtaleSepClosedPoint.subsingleton_cohomology_succ K
      ((pushforward p).obj F) q
  exact (cohomologyEquiv p F (q + 1)).injective.subsingleton

end PhilipponEtaleFiniteCohomology
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

namespace PhilipponFilteredCoproductVanishing

universe u v u' v' w

/-- Finite coproducts and filtered colimits suffice to preserve a small coproduct. -/
noncomputable def isColimit_mapCofan {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    [HasColimitsOfSize.{w, w} C] [HasFiniteCoproducts C]
    (H : C ⥤ D) [PreservesFiniteCoproducts H] [PreservesFilteredColimitsOfSize.{w, w} H]
    {α : Type w} (b : α → C) :
    IsColimit (Cofan.mk (H.obj (∐ b)) (fun j => H.map (Sigma.ι b j)) : Cofan (H.obj ∘ b)) := by
  let K := CoproductsFromFiniteFiltered.liftToFinsetObj (Discrete.functor b)
  let c := CoproductsFromFiniteFiltered.finiteSubcoproductsCocone b
  let hc := isColimitOfPreserves H (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone b)
  let bS (s : Finset (Discrete α)) : s → C := fun i => b i.val.as
  let hS (s : Finset (Discrete α)) := isColimitOfHasCoproductOfPreservesColimit H (bS s)
  let mapS {s s' : Finset (Discrete α)} (h : s ⟶ s') : (∐ bS s) ⟶ (∐ bS s') := K.map h
  let tS (t : Cofan (H.obj ∘ b)) (s : Finset (Discrete α)) : Cofan (H.obj ∘ bS s) :=
    Cofan.mk t.pt (fun j => t.inj j.val.as)
  let descS (t : Cofan (H.obj ∘ b)) (s : Finset (Discrete α)) : H.obj (∐ bS s) ⟶ t.pt :=
    (hS s).desc (tS t s)
  have hfac (t : Cofan (H.obj ∘ b)) (s : Finset (Discrete α)) (j : s) :
      H.map (Sigma.ι (bS s) j) ≫ descS t s = t.inj j.val.as :=
    (hS s).fac (tS t s) ⟨j⟩
  have hinj (s : Finset (Discrete α)) (j : s) :
      H.map (Sigma.ι (bS s) j) ≫ (H.mapCocone c).ι.app s = H.map (Sigma.ι b j.val.as) := by
    change H.map (Sigma.ι (bS s) j) ≫ H.map (Sigma.desc fun i : s => Sigma.ι b i.val.as) = _
    rw [← H.map_comp, Sigma.ι_desc]
  let tc (t : Cofan (H.obj ∘ b)) : Cocone (K ⋙ H) := by
    refine ⟨t.pt, { app := descS t, naturality := ?_ }⟩
    intro s s' h
    change H.map (mapS h) ≫ descS t s' = descS t s ≫ 𝟙 t.pt
    rw [Category.comp_id]
    apply Cofan.IsColimit.hom_ext (hS s)
    intro j
    let j' : s' := ⟨j.val, h.down.down j.property⟩
    have hj : Sigma.ι (bS s) j ≫ mapS h = Sigma.ι (bS s') j' := by
      change Sigma.ι (bS s) j ≫ Sigma.desc (fun i : s =>
        Sigma.ι (bS s') ⟨i.val, h.down.down i.property⟩) = _
      rw [Sigma.ι_desc]
    change H.map (Sigma.ι (bS s) j) ≫ H.map (mapS h) ≫ descS t s' =
      H.map (Sigma.ι (bS s) j) ≫ descS t s
    rw [← Category.assoc, ← H.map_comp, hj, hfac t s' j', hfac t s j]
  refine Cofan.IsColimit.mk _ (fun t => hc.desc (tc t)) ?_ ?_
  · intro t j
    let s : Finset (Discrete α) := {⟨j⟩}
    let k : s := ⟨⟨j⟩, by simp [s]⟩
    change H.map (Sigma.ι b k.val.as) ≫ hc.desc (tc t) = t.inj k.val.as
    rw [← hinj s k, Category.assoc, hc.fac (tc t) s]
    exact hfac t s k
  · intro t m hm
    apply hc.hom_ext
    intro s
    rw [hc.fac (tc t) s]
    apply Cofan.IsColimit.hom_ext (hS s)
    intro j
    change H.map (Sigma.ι (bS s) j) ≫ (H.mapCocone c).ι.app s ≫ m =
      H.map (Sigma.ι (bS s) j) ≫ descS t s
    rw [← Category.assoc, hinj s j]
    exact (hm j.val.as).trans (hfac t s j).symm

/-- A functor which preserves finite coproducts and filtered colimits sends
a coproduct to a zero object if it sends every summand to a zero object. -/
theorem isZero_obj_coproduct {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    [HasColimitsOfSize.{w, w} C] [HasFiniteCoproducts C] [HasZeroMorphisms D]
    (H : C ⥤ D) [PreservesFiniteCoproducts H] [PreservesFilteredColimitsOfSize.{w, w} H]
    {α : Type w} (b : α → C) (hSummand : ∀ x, IsZero (H.obj (b x))) :
    IsZero (H.obj (∐ b)) := by
  rw [IsZero.iff_id_eq_zero]
  apply Cofan.IsColimit.hom_ext (isColimit_mapCofan H b)
  intro j
  exact (hSummand j).eq_of_src _ _

end PhilipponFilteredCoproductVanishing
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace
open PhilipponEtaleClosedPushforward (pushforward)
open PhilipponKummerSequence (units)

noncomputable section

namespace PhilipponEtaleCurveDivisorReduction

universe u

private abbrev Ab (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

local instance etaleHasColimits (X : Scheme.{u}) : HasColimitsOfSize.{u, u} (Ab X) := by
  let : HasColimitsOfSize.{u, u} AddCommGrpCat.{u} := AddCommGrpCat.hasColimitsOfSize.{u, u, u}
  exact Sheaf.instHasColimitsOfSize

/-- The summand of the divisor sheaf supported at a closed point. -/
def divisorSummand (X : Scheme.{u}) (x : closedPoints X) : Ab X :=
  let Z := Spec (X.residueField x.val)
  (pushforward (X.fromSpecResidueField x.val)).obj
    ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))

private theorem hasDivisorCoproduct (X : Scheme.{u}) : HasCoproduct (divisorSummand X) :=
  ((etaleHasColimits X).has_colimits_of_shape (Discrete (closedPoints X))).has_colimit
    (Discrete.functor (divisorSummand X))

/-- The étale divisor sheaf is the coproduct of the constant integer
sheaves supported at each closed point. -/
def divisorSheaf (X : Scheme.{u}) : Ab X := by
  letI := hasDivisorCoproduct X
  exact ∐ divisorSummand X

/-- The canonical inclusion of a closed-point summand. -/
def divisorInclusion (X : Scheme.{u}) (x : closedPoints X) : divisorSummand X x ⟶ divisorSheaf X := by
  letI := hasDivisorCoproduct X
  exact Sigma.ι (divisorSummand X) x

/-- A functor that preserves finite coproducts and filtered colimits takes
the divisor sheaf to the coproduct of the images of the closed-point summands. -/
def isColimit_mapDivisorCofan (X : Scheme.{u}) (H : Ab X ⥤ AddCommGrpCat.{u})
    [PreservesFiniteCoproducts H] [PreservesFilteredColimitsOfSize.{u, u} H] :
    IsColimit (Cofan.mk (H.obj (divisorSheaf X)) (fun x => H.map (divisorInclusion X x)) :
      Cofan (H.obj ∘ divisorSummand X)) :=
  PhilipponFilteredCoproductVanishing.isColimit_mapCofan H (divisorSummand X)

/-- Positive-degree cohomology vanishes for the direct image of any abelian
étale sheaf on a closed point over a separably closed base field. -/
theorem subsingleton_closedPoint_pushforward
    (K : Type u) [Field K] [IsSepClosed K] {X : Scheme.{u}} (r : X ⟶ Spec (.of K))
    [LocallyOfFiniteType r] (x : X) (hx : IsClosed ({x} : Set X))
    (F : Ab (Spec (X.residueField x))) (q : ℕ) :
    Subsingleton (((pushforward (X.fromSpecResidueField x)).obj F).H (q + 1)) := by
  let i := X.fromSpecResidueField x
  let : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hx
  let : IsFinite (i ≫ r) :=
    (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace (f := i ≫ r)).mpr inferInstance
  let : Subsingleton (F.H (q + 1)) :=
    PhilipponEtaleFiniteCohomology.subsingleton_cohomology_succ (i ≫ r) F q
  let e := PhilipponEtaleClosedCohomology.cohomologyEquiv i F (q + 1)
  exact ⟨fun a b => e.symm.injective (Subsingleton.elim (α := F.H (q + 1)) _ _)⟩

set_option maxHeartbeats 1200000 in
/-- If the given cohomology functor commutes with filtered colimits, the
divisor sheaf has no positive cohomology over a separably closed field. -/
theorem subsingleton_divisorSheaf
    (K : Type u) [Field K] [IsSepClosed K] {X : Scheme.{u}} (r : X ⟶ Spec (.of K))
    [LocallyOfFiniteType r] (q : ℕ)
    (hH : PreservesFilteredColimitsOfSize.{u, u} (Sheaf.functorH X.smallEtaleTopology (q + 1))) :
    Subsingleton ((divisorSheaf X).H (q + 1)) := by
  let H := Sheaf.functorH X.smallEtaleTopology (q + 1)
  let : PreservesFilteredColimitsOfSize.{u, u} H := hH
  let b := divisorSummand X
  have hSummand (x : closedPoints X) : IsZero (H.obj (b x)) := by
    apply AddCommGrpCat.isZero_iff_subsingleton.mpr
    exact subsingleton_closedPoint_pushforward K r x.val x.property _ q
  exact AddCommGrpCat.isZero_iff_subsingleton.mp
    (PhilipponFilteredCoproductVanishing.isZero_obj_coproduct H b hSummand)

/-- In the divisor sequence, vanishing for generic units and for divisors
in the adjacent degrees gives higher vanishing for the units sheaf. -/
theorem subsingleton_units_of_divisor_sequence {X : Scheme.{u}} {P D : Ab X}
    (i : units X ⟶ P) (v : P ⟶ D) (hv : i ≫ v = 0)
    (hS : (ShortComplex.mk i v hv).ShortExact) (q : ℕ)
    (hP : Subsingleton (P.H (q + 2))) (hD : Subsingleton (D.H (q + 1))) :
    Subsingleton ((units X).H (q + 2)) := by
  let C := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  refine subsingleton_of_forall_eq 0 ?_
  intro x
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ C hS x
    (hP.elim (x.comp (Ext.mk₀ i) (add_zero (q + 2))) 0) rfl
  rw [← hy, hD.elim y 0, Ext.zero_comp]

/-- Higher vanishing for units follows from the divisor sequence, continuity
for divisor cohomology, and acyclicity of units on the generic point. -/
theorem subsingleton_units_of_genericPoint
    (K : Type u) [Field K] [IsSepClosed K] {X : Scheme.{u}} [IsIntegral X]
    (r : X ⟶ Spec (.of K)) [LocallyOfFiniteType r] (q : ℕ)
    (hH : PreservesFilteredColimitsOfSize.{u, u} (Sheaf.functorH X.smallEtaleTopology (q + 1)))
    (j := X.fromSpecResidueField (genericPoint X))
    (G := units (Spec (X.residueField (genericPoint X))))
    (i : units X ⟶ (pushforward j).obj G) (v : (pushforward j).obj G ⟶ divisorSheaf X)
    (hv : i ≫ v = 0) (hS : (ShortComplex.mk i v hv).ShortExact)
    (hR : ∀ m : ℕ, IsZero (((pushforward j).rightDerived (m + 1)).obj G))
    (hG : Subsingleton (G.H (q + 2))) : Subsingleton ((units X).H (q + 2)) := by
  have hP : Subsingleton (((pushforward j).obj G).H (q + 2)) :=
    (PhilipponEtaleAcyclicCohomology.cohomologyEquiv j G hR (q + 2)).injective.subsingleton
  exact subsingleton_units_of_divisor_sequence i v hv hS q hP (subsingleton_divisorSheaf K r q hH)

end PhilipponEtaleCurveDivisorReduction
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open PhilipponEtaleAffineSections (sectionsAt)
open PhilipponEtaleBaseChangeComparison (baseChange)
open PhilipponEtaleCurveDivisorReduction (divisorSheaf divisorSummand divisorInclusion isColimit_mapDivisorCofan)
open PhilipponEtaleTwoAffineFilteredSections (AffineLifting)

noncomputable section

namespace PhilipponEtaleDivisorSections

universe u

/-- Closed points of a locally quasi-finite scheme over a Jacobson scheme
are the points of the fibers over closed points of the base. -/
def closedPointsEquivSigmaFiber {X Y : Scheme.{u}} [JacobsonSpace X]
    (f : Y ⟶ X) [LocallyOfFiniteType f] [LocallyQuasiFinite f] :
    (Σ x : closedPoints X, f.fiber x.val) ≃ closedPoints Y := by
  let g : closedPoints Y → closedPoints X := fun y =>
    ⟨f y.val, f.closePoints_subset_preimage_closedPoints y.property⟩
  have hclosed (x : closedPoints X) (z : f.fiber x.val) : IsClosed ({f.fiberι x.val z} : Set Y) := by
    let : IsClosedImmersion (X.fromSpecResidueField x.val) :=
      isClosed_singleton_iff_isClosedImmersion.mp x.property
    let : IsClosedImmersion (f.fiberι x.val) :=
      inferInstanceAs (IsClosedImmersion (pullback.fst f (X.fromSpecResidueField x.val)))
    simpa only [Set.image_singleton] using (f.fiberι x.val).isClosedMap _ (isClosed_discrete {z})
  let e (x : closedPoints X) : f.fiber x.val ≃ {y : closedPoints Y // g y = x} :=
    { toFun := fun z => ⟨⟨f.fiberι x.val z, hclosed x z⟩,
        Subtype.ext (f.fiberHomeo x.val z).property⟩
      invFun := fun y => (f.fiberHomeo x.val).symm ⟨y.val.val, congrArg Subtype.val y.property⟩
      left_inv := fun z => (f.fiberHomeo x.val).symm_apply_apply z
      right_inv := fun y => Subtype.ext (Subtype.ext
        (f.fiberι_fiberHomeo_symm x.val ⟨y.val.val, congrArg Subtype.val y.property⟩)) }
  exact (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)

/-- The summand supported at a closed point evaluates to integer-valued
functions on the fiber of the étale chart over that point. -/
def summandSectionsEquiv {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f]
    [LocallyQuasiFinite f] (x : closedPoints X) :
    (sectionsAt f).obj (divisorSummand X x) ≃+ (f.fiber x.val → ℤ) := by
  let Z := Spec (X.residueField x.val)
  let T := (baseChange (X.fromSpecResidueField x.val)).obj (Scheme.Etale.mk f)
  let A := ULift.{u} ℤ
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let H := (sheafSections Z.smallEtaleTopology AddCommGrpCat.{u}).obj (op T)
  let e := H.mapIso (PhilipponEtaleConstantDegreeZero.constantSheafIso Z A)
  let : DiscreteTopology (f.fiber x.val) := inferInstance
  let d : C(f.fiber x.val, A) ≃+ (f.fiber x.val → ℤ) :=
    { toFun := fun s z => (s z).down
      invFun := fun s => ⟨fun z => ULift.up (s z), continuous_of_discreteTopology⟩
      left_inv := fun s => ContinuousMap.ext (fun _ => rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact e.addCommGroupIsoToAddEquiv.trans d

/-- Restriction of a closed-point summand acts by pullback of functions on the fiber. -/
theorem summandSectionsEquiv_restrict {X : Scheme.{u}} {U V : X.Etale} (g : U ⟶ V)
    [LocallyQuasiFinite U.hom] [LocallyQuasiFinite V.hom] (x : closedPoints X)
    (b : (sectionsAt V.hom).obj (divisorSummand X x)) (z : U.hom.fiber x.val) :
    summandSectionsEquiv U.hom x ((divisorSummand X x).obj.map g.op b) z =
      summandSectionsEquiv V.hom x b (((baseChange (X.fromSpecResidueField x.val)).map g).left z) := by
  let Z := Spec (X.residueField x.val)
  let A := ULift.{u} ℤ
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let W := baseChange (X.fromSpecResidueField x.val)
  let h := (W.map g).op
  let F := (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of A)
  let G := PhilipponEtaleConstantDegreeZero.continuousSheaf Z A
  let t : F ⟶ G := (PhilipponEtaleConstantDegreeZero.constantSheafIso Z A).hom
  have hn := congrArg (fun v : F.obj.obj (op (W.obj V)) ⟶ G.obj.obj (op (W.obj U)) => v b)
    (t.hom.naturality h)
  exact congrArg (fun s : C(U.hom.fiber x.val, A) => (s z).down) hn

open scoped Classical in
private def dfinsuppCofan {α : Type u} (B : α → AddCommGrpCat.{u}) : Cofan B :=
  Cofan.mk (AddCommGrpCat.of (Π₀ i, B i))
    (fun i => AddCommGrpCat.ofHom (DFinsupp.singleAddHom (fun j => B j) i))

open scoped Classical in
private def isColimit_dfinsuppCofan {α : Type u} (B : α → AddCommGrpCat.{u}) :
    IsColimit (dfinsuppCofan B) := by
  refine Cofan.IsColimit.mk _ (fun t => AddCommGrpCat.ofHom (DFinsupp.liftAddHom fun i => (t.inj i).hom)) ?_ ?_
  · intro t i
    apply ConcreteCategory.hom_ext
    intro a
    exact DFinsupp.liftAddHom_apply_single (fun i => (t.inj i).hom) i a
  · intro t m hm
    change AddCommGrpCat.ofHom m.hom = AddCommGrpCat.ofHom (DFinsupp.liftAddHom fun i => (t.inj i).hom)
    congr 1
    apply DFinsupp.addHom_ext
    intro i a
    rw [DFinsupp.liftAddHom_apply_single]
    exact congrArg (fun g : B i ⟶ t.pt => g.hom a) (hm i)

private def sectionCofanIsColimit (hLift : AffineLifting.{u}) {X Y : Scheme.{u}} [IsAffine Y]
    (f : Y ⟶ X) [Etale f] :
    IsColimit (Cofan.mk ((sectionsAt f).obj (divisorSheaf X))
      (fun x => (sectionsAt f).map (divisorInclusion X x)) : Cofan ((sectionsAt f).obj ∘ divisorSummand X)) := by
  let H := sectionsAt f
  let : PreservesFilteredColimitsOfSize.{u, u} H :=
    PhilipponEtaleAffineSections.preservesFilteredColimits_sectionsAt hLift f
  exact isColimit_mapDivisorCofan X H

/-- A divisor section on an affine étale chart has a finitely supported
family of integer-valued functions on the closed fibers. -/
def divisorSectionsByFiber (hLift : AffineLifting.{u}) {X Y : Scheme.{u}} [IsAffine Y]
    (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] :
    (sectionsAt f).obj (divisorSheaf X) ≃+ (Π₀ x : closedPoints X, f.fiber x.val → ℤ) :=
  let e := (sectionCofanIsColimit hLift f).coconePointUniqueUpToIso
    (isColimit_dfinsuppCofan ((sectionsAt f).obj ∘ divisorSummand X))
  e.addCommGroupIsoToAddEquiv.trans (DFinsupp.mapRange.addEquiv (summandSectionsEquiv f))

open scoped Classical in
/-- Under the fiber description of sections, a summand contributes only to its own fiber. -/
theorem divisorSectionsByFiber_inclusion (hLift : AffineLifting.{u}) {X Y : Scheme.{u}}
    [IsAffine Y] (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] (x : closedPoints X)
    (b : (sectionsAt f).obj (divisorSummand X x)) :
    divisorSectionsByFiber hLift f ((sectionsAt f).map (divisorInclusion X x) b) =
      DFinsupp.single x (summandSectionsEquiv f x b) := by
  let H := sectionsAt f
  let B := H.obj ∘ divisorSummand X
  let h := sectionCofanIsColimit hLift f
  let hD := isColimit_dfinsuppCofan B
  let e := h.coconePointUniqueUpToIso hD
  have he : H.map (divisorInclusion X x) ≫ e.hom =
      AddCommGrpCat.ofHom (DFinsupp.singleAddHom (fun j => B j) x) := by
    let inj (d : DecidableEq (closedPoints X)) : B x ⟶ AddCommGrpCat.of (Π₀ j, B j) :=
      AddCommGrpCat.ofHom (@DFinsupp.singleAddHom (closedPoints X) (fun j => B j) d _ x)
    have hh : H.map (divisorInclusion X x) ≫ e.hom = inj (fun i j => Classical.propDecidable (i = j)) :=
      h.comp_coconePointUniqueUpToIso_hom hD ⟨x⟩
    exact hh.trans (congrArg inj (Subsingleton.elim _ _))
  have hb : e.hom (H.map (divisorInclusion X x) b) = DFinsupp.single x b :=
    congrArg (fun a : B x ⟶ AddCommGrpCat.of (Π₀ j, B j) => a b) he
  change DFinsupp.mapRange (fun j => summandSectionsEquiv f j)
    (fun j => (summandSectionsEquiv f j).map_zero) (e.hom (H.map (divisorInclusion X x) b)) = _
  rw [hb, DFinsupp.mapRange_single]

/-- On an affine étale chart, sections of the divisor sheaf are finite
integer combinations of the closed points of the chart. -/
def divisorSectionsEquiv (hLift : AffineLifting.{u}) {X Y : Scheme.{u}} [JacobsonSpace X]
    [IsAffine Y] (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] [QuasiCompact f] :
    (sectionsAt f).obj (divisorSheaf X) ≃+ (closedPoints Y →₀ ℤ) := by
  let (x : closedPoints X) : Finite (f.fiber x.val) := inferInstance
  let d := DFinsupp.mapRange.addEquiv (fun x : closedPoints X =>
    (Finsupp.addEquivFunOnFinite (M := ℤ) (ι := f.fiber x.val)).symm)
  exact (divisorSectionsByFiber hLift f).trans
    (d.trans ((sigmaFinsuppAddEquivDFinsupp).symm.trans
      (Finsupp.domCongr (closedPointsEquivSigmaFiber f))))

/-- The coefficient at a point of a closed fiber is the corresponding value of the section. -/
theorem divisorSectionsEquiv_apply (hLift : AffineLifting.{u}) {X Y : Scheme.{u}}
    [JacobsonSpace X] [IsAffine Y] (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] [QuasiCompact f]
    (s : (sectionsAt f).obj (divisorSheaf X)) (x : closedPoints X) (z : f.fiber x.val) :
    divisorSectionsEquiv hLift f s (closedPointsEquivSigmaFiber f ⟨x, z⟩) =
      divisorSectionsByFiber hLift f s x z := by
  let (x : closedPoints X) : Finite (f.fiber x.val) := inferInstance
  let d := DFinsupp.mapRange.addEquiv (fun x : closedPoints X =>
    (Finsupp.addEquivFunOnFinite (M := ℤ) (ι := f.fiber x.val)).symm)
  let e := closedPointsEquivSigmaFiber f
  change Finsupp.equivMapDomain e ((sigmaFinsuppEquivDFinsupp).symm
    (d (divisorSectionsByFiber hLift f s))) (e ⟨x, z⟩) = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, sigmaFinsuppEquivDFinsupp_symm_apply]
  rfl

private def fiberCoefficient (hLift : AffineLifting.{u}) {X Y : Scheme.{u}} [IsAffine Y]
    (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] (x : closedPoints X) (z : f.fiber x.val) :
    (sectionsAt f).obj (divisorSheaf X) ⟶ AddCommGrpCat.of (ULift.{u} ℤ) :=
  AddCommGrpCat.ofHom {
    toFun := fun s => ULift.up (divisorSectionsByFiber hLift f s x z)
    map_zero' := by rw [map_zero]; rfl
    map_add' := by
      intro a b
      rw [map_add]
      rfl }

/-- Divisor coefficients restrict by pullback of functions on each closed fiber. -/
theorem divisorSectionsByFiber_restrict (hLift : AffineLifting.{u}) {X : Scheme.{u}}
    {U V : X.Etale} (g : U ⟶ V) [IsAffine U.left] [IsAffine V.left]
    [LocallyQuasiFinite U.hom] [LocallyQuasiFinite V.hom]
    (s : (sectionsAt V.hom).obj (divisorSheaf X)) (x : closedPoints X) (z : U.hom.fiber x.val) :
    divisorSectionsByFiber hLift (X := X) (Y := U.left) U.hom ((divisorSheaf X).obj.map g.op s) x z =
      divisorSectionsByFiber hLift (X := X) (Y := V.left) V.hom s x
        (((baseChange (X.fromSpecResidueField x.val)).map g).left z) := by
  classical
  let z' : V.hom.fiber x.val := ((baseChange (X.fromSpecResidueField x.val)).map g).left z
  let P := divisorSheaf X
  let a := fiberCoefficient hLift (X := X) (Y := U.left) U.hom x z
  let b := fiberCoefficient hLift (X := X) (Y := V.left) V.hom x z'
  have h : P.obj.map g.op ≫ a = b := by
    apply Cofan.IsColimit.hom_ext (sectionCofanIsColimit hLift (X := X) (Y := V.left) V.hom)
    intro y
    apply ConcreteCategory.hom_ext
    intro t
    let i := divisorInclusion X y
    change ULift.up (divisorSectionsByFiber hLift (X := X) (Y := U.left) U.hom
        (P.obj.map g.op ((sectionsAt V.hom).map i t)) x z) =
      ULift.up (divisorSectionsByFiber hLift (X := X) (Y := V.left) V.hom ((sectionsAt V.hom).map i t) x z')
    have hi : P.obj.map g.op ((sectionsAt V.hom).map i t) =
        (sectionsAt U.hom).map i ((divisorSummand X y).obj.map g.op t) :=
      congrArg (fun v : (sectionsAt V.hom).obj (divisorSummand X y) ⟶ (sectionsAt U.hom).obj P => v t)
        (i.hom.naturality g.op).symm
    have hu := divisorSectionsByFiber_inclusion hLift (X := X) (Y := U.left) U.hom y
      ((divisorSummand X y).obj.map g.op t)
    have hv := divisorSectionsByFiber_inclusion hLift (X := X) (Y := V.left) V.hom y t
    have h₁ := congrArg (fun b => divisorSectionsByFiber hLift (X := X) (Y := U.left) U.hom b x z) hi
    have h₂ := congrArg (fun b : Π₀ w : closedPoints X, U.hom.fiber w.val → ℤ => b x z) hu
    have h₃ := congrArg (fun b : Π₀ w : closedPoints X, V.hom.fiber w.val → ℤ => b x z') hv
    refine congrArg ULift.up (h₁.trans (h₂.trans (Eq.trans ?_ h₃.symm)))
    by_cases hxy : x = y
    · subst y
      rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
      exact summandSectionsEquiv_restrict g x t z
    · trans (0 : ℤ)
      · exact congrFun (DFinsupp.single_eq_of_ne
          (β := fun w : closedPoints X => U.hom.fiber w.val → ℤ)
          (b := summandSectionsEquiv U.hom y ((divisorSummand X y).obj.map g.op t)) hxy) z
      · exact (congrFun (DFinsupp.single_eq_of_ne
          (β := fun w : closedPoints X => V.hom.fiber w.val → ℤ)
          (b := summandSectionsEquiv V.hom y t) hxy) z').symm
  exact congrArg (fun v : (sectionsAt V.hom).obj P ⟶ AddCommGrpCat.of (ULift.{u} ℤ) => (v s).down) h

/-- The finitely supported divisor groups on affine charts restrict by
pulling back the coefficient of each point. -/
theorem divisorSectionsEquiv_restrict (hLift : AffineLifting.{u}) {X : Scheme.{u}} [JacobsonSpace X]
    {U V : X.Etale} (g : U ⟶ V) [IsAffine U.left] [IsAffine V.left]
    [LocallyQuasiFinite U.hom] [LocallyQuasiFinite V.hom] [QuasiCompact U.hom] [QuasiCompact V.hom]
    (s : (sectionsAt V.hom).obj (divisorSheaf X)) (x : closedPoints X) (z : U.hom.fiber x.val) :
    divisorSectionsEquiv hLift (X := X) (Y := U.left) U.hom ((divisorSheaf X).obj.map g.op s)
        (closedPointsEquivSigmaFiber (X := X) (Y := U.left) U.hom ⟨x, z⟩) =
      divisorSectionsEquiv hLift (X := X) (Y := V.left) V.hom s
        (closedPointsEquivSigmaFiber (X := X) (Y := V.left) V.hom
        ⟨x, ((baseChange (X.fromSpecResidueField x.val)).map g).left z⟩) := by
  rw [divisorSectionsEquiv_apply hLift (X := X) (Y := U.left),
    divisorSectionsEquiv_apply hLift (X := X) (Y := V.left)]
  exact divisorSectionsByFiber_restrict hLift g s x z

/-- Evaluating a restricted divisor at a closed point gives its coefficient
at the image point on the larger chart. -/
theorem divisorSectionsEquiv_restrict_closedPoint (hLift : AffineLifting.{u})
    {X : Scheme.{u}} [JacobsonSpace X] {U V : X.Etale} (g : U ⟶ V)
    [IsAffine U.left] [IsAffine V.left]
    [LocallyQuasiFinite U.hom] [LocallyQuasiFinite V.hom] [QuasiCompact U.hom] [QuasiCompact V.hom]
    (s : (sectionsAt V.hom).obj (divisorSheaf X)) (y : closedPoints U.left)
    (hy : IsClosed ({g.left y.val} : Set V.left)) :
    divisorSectionsEquiv hLift (X := X) (Y := U.left) U.hom ((divisorSheaf X).obj.map g.op s) y =
      divisorSectionsEquiv hLift (X := X) (Y := V.left) V.hom s ⟨g.left y.val, hy⟩ := by
  let e := closedPointsEquivSigmaFiber (X := X) (Y := U.left) U.hom
  obtain ⟨⟨x, z⟩, rfl⟩ := e.surjective y
  refine (divisorSectionsEquiv_restrict hLift g s x z).trans ?_
  congr 1
  apply Subtype.ext
  let i := X.fromSpecResidueField x.val
  change V.hom.fiberι x.val (((baseChange i).map g).left z) = g.left (U.hom.fiberι x.val z)
  exact congrArg (fun a : U.hom.fiber x.val ⟶ V.left => a z)
    (PhilipponEtaleBaseChangeComparison.map_isPullback i g).w.symm

end PhilipponEtaleDivisorSections
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open PhilipponCurvePrincipalDivisor (principalDivisor pullbackFunctionField)
open PhilipponEtaleAffineSections (sectionsAt)
open PhilipponEtaleBaseChangeComparison (baseChange map_isPullback)
open PhilipponEtaleChartDivisor (divisorOnChart genericFiberUnitsEquiv)
open PhilipponEtaleClosedPushforward (pushforward)
open PhilipponEtaleCurveDivisorReduction (divisorSheaf)
open PhilipponEtaleDivisorSections (divisorSectionsEquiv)
open PhilipponEtaleTwoAffineFilteredSections (AffineLifting)
open PhilipponKummerBaseChange (unitsToPushforward)
open PhilipponKummerSequence (units)

namespace PhilipponEtaleDivisorChartExactness

universe u

/-- The direct image of units on the generic point. -/
noncomputable def genericUnits (X : Scheme.{u}) [IsIntegral X] :=
  (pushforward (X.fromSpecResidueField (genericPoint X))).obj
    (units (Spec (X.residueField (genericPoint X))))

/-- The divisor of a generic unit on an integral affine étale chart. -/
noncomputable def divisorAt (hLift : AffineLifting.{u}) {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [JacobsonSpace X] [IsAffine Y] [IsLocallyNoetherian Y]
    [NoetherianSpace Y] (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] [QuasiCompact f]
    [IsDominant f] (hY : topologicalKrullDim Y ≤ 1) :
    (sectionsAt f).obj (genericUnits X) ⟶ (sectionsAt f).obj (divisorSheaf X) :=
  AddCommGrpCat.ofHom ((divisorSectionsEquiv hLift f).symm.toAddMonoidHom.comp (divisorOnChart hY f))

theorem divisorSectionsEquiv_divisorAt (hLift : AffineLifting.{u}) {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [JacobsonSpace X] [IsAffine Y] [IsLocallyNoetherian Y]
    [NoetherianSpace Y] (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] [QuasiCompact f]
    [IsDominant f] (hY : topologicalKrullDim Y ≤ 1) (a : (sectionsAt f).obj (genericUnits X)) :
    divisorSectionsEquiv hLift f (divisorAt hLift f hY a) = divisorOnChart hY f a :=
  (divisorSectionsEquiv hLift f).apply_symm_apply _

/-- The same divisor maps give injectivity, exactness, and local surjectivity on each chart. -/
theorem divisorAt_exact_and_locally_surjective (hLift : AffineLifting.{u})
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [JacobsonSpace X]
    [IsAffine Y] [IsLocallyNoetherian Y] [NoetherianSpace Y]
    (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] [QuasiCompact f] [IsDominant f]
    (hY : topologicalKrullDim Y = 1) (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) :
    let i := (sectionsAt f).map (unitsToPushforward (X.fromSpecResidueField (genericPoint X)))
    Function.Injective i ∧ Function.Exact i (divisorAt hLift f hY.le) ∧
      ∀ (s : (sectionsAt f).obj (divisorSheaf X)) (y : Y),
        ∃ (a : (sectionsAt f).obj (genericUnits X)) (U : Y.Opens), y ∈ U ∧
          ∀ x : closedPoints Y, x.val ∈ U →
            divisorSectionsEquiv hLift f (divisorAt hLift f hY.le a) x = divisorSectionsEquiv hLift f s x := by
  let e := divisorSectionsEquiv hLift f
  let d := divisorOnChart hY.le f
  obtain ⟨hi, hd, hl⟩ := PhilipponEtaleChartDivisor.exact_and_locally_surjective_divisorOnChart hY hreg f
  refine ⟨hi, ?_, ?_⟩
  · intro a
    change e.symm (d a) = 0 ↔ _
    have hz : e.symm (d a) = 0 ↔ d a = 0 := by rw [← e.symm.map_zero, e.symm.injective.eq_iff]
    exact hz.trans (hd a)
  · intro s y
    obtain ⟨a, U, hy, ha⟩ := hl (e s) y
    refine ⟨a, U, hy, fun x hx => ?_⟩
    rw [divisorSectionsEquiv_divisorAt]
    exact ha x hx

/-- On an integral affine étale chart of a regular curve, the divisor map
on sections of the generic units has kernel the regular units. Every divisor
section agrees near each point with the image of a generic unit. -/
theorem exists_divisor_on_affine_etale_chart (hLift : AffineLifting.{u})
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [JacobsonSpace X]
    [IsAffine Y] [IsLocallyNoetherian Y] [NoetherianSpace Y]
    (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] [QuasiCompact f] [IsDominant f]
    (hY : topologicalKrullDim Y = 1) (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) :
    let i := (sectionsAt f).map (unitsToPushforward (X.fromSpecResidueField (genericPoint X)))
    ∃ v : (sectionsAt f).obj (genericUnits X) ⟶ (sectionsAt f).obj (divisorSheaf X),
      Function.Injective i ∧ Function.Exact i v ∧
        ∀ (s : (sectionsAt f).obj (divisorSheaf X)) (y : Y),
          ∃ (a : (sectionsAt f).obj (genericUnits X)) (U : Y.Opens), y ∈ U ∧
            ∀ x : closedPoints Y, x.val ∈ U →
              divisorSectionsEquiv hLift f (v a) x = divisorSectionsEquiv hLift f s x :=
  ⟨divisorAt hLift f hY.le, divisorAt_exact_and_locally_surjective hLift f hY hreg⟩

/-- The divisor maps commute with restriction between integral affine étale charts of regular curves. -/
theorem divisorAt_naturality (hLift : AffineLifting.{u}) {X : Scheme.{u}} [IsIntegral X] [JacobsonSpace X]
    {U V : X.Etale} (g : U ⟶ V)
    [IsIntegral U.left] [IsIntegral V.left] [IsAffine U.left] [IsAffine V.left]
    [IsLocallyNoetherian U.left] [IsLocallyNoetherian V.left] [NoetherianSpace U.left] [NoetherianSpace V.left]
    [LocallyQuasiFinite U.hom] [LocallyQuasiFinite V.hom] [QuasiCompact U.hom] [QuasiCompact V.hom]
    [IsDominant U.hom] [IsDominant V.hom]
    (hU : topologicalKrullDim U.left = 1) (hV : topologicalKrullDim V.left = 1)
    (hrU : ∀ y : U.left, IsRegularLocalRing (U.left.presheaf.stalk y))
    (hrV : ∀ y : V.left, IsRegularLocalRing (V.left.presheaf.stalk y)) :
    (genericUnits X).obj.map g.op ≫ divisorAt hLift (X := X) (Y := U.left) U.hom hU.le =
      divisorAt hLift (X := X) (Y := V.left) V.hom hV.le ≫ (divisorSheaf X).obj.map g.op := by
  let f : U.left ⟶ X := U.hom
  let b : V.left ⟶ X := V.hom
  let q : U.left ⟶ V.left := g.left
  let : Etale q := inferInstanceAs (Etale g.left)
  let : IsDominant q := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace q q.isOpenMap⟩
  let : JacobsonSpace V.left := LocallyOfFiniteType.jacobsonSpace b
  let j := X.fromSpecResidueField (genericPoint X)
  let k : f.fiber (genericPoint X) ⟶ b.fiber (genericPoint X) := ((baseChange j).map g).left
  have hk : k ≫ b.fiberι (genericPoint X) = f.fiberι (genericPoint X) ≫ q := (map_isPullback j g).w.symm
  let D := divisorSheaf X
  let P := genericUnits X
  let du := divisorAt hLift f hU.le
  let dv := divisorAt hLift b hV.le
  apply ConcreteCategory.hom_ext
  intro a
  change du (P.obj.map g.op a) = D.obj.map g.op (dv a)
  apply (divisorSectionsEquiv hLift f).injective
  ext y
  have hy : IsClosed ({q y.val} : Set V.left) := q.closePoints_subset_preimage_closedPoints y.property
  let z : closedPoints V.left := ⟨q y.val, hy⟩
  have ha : genericFiberUnitsEquiv f (P.obj.map g.op a) =
      (Units.map (pullbackFunctionField q).toMonoidHom).toAdditive (genericFiberUnitsEquiv b a) := by
    let a' : Additive (Γ(b.fiber (genericPoint X), ⊤)ˣ) := a
    apply Units.ext
    exact PhilipponEtaleChartDivisor.genericFiberSectionsEquiv_naturality f b q k hk
      (a'.toMul : Γ(b.fiber (genericPoint X), ⊤))
  calc
    divisorSectionsEquiv hLift f (du (P.obj.map g.op a)) y =
        principalDivisor U.left hU.le (genericFiberUnitsEquiv f (P.obj.map g.op a)) y :=
      congrArg (fun d : closedPoints U.left →₀ ℤ => d y)
        (divisorSectionsEquiv_divisorAt hLift f hU.le (P.obj.map g.op a))
    _ = principalDivisor V.left hV.le (genericFiberUnitsEquiv b a) z := by
      rw [ha]
      exact PhilipponCurvePrincipalDivisor.principalDivisor_pullback_apply_of_regular
        hV hU hrV hrU q y hy (genericFiberUnitsEquiv b a)
    _ = divisorSectionsEquiv hLift b (dv a) z :=
      (congrArg (fun d : closedPoints V.left →₀ ℤ => d z) (divisorSectionsEquiv_divisorAt hLift b hV.le a)).symm
    _ = divisorSectionsEquiv hLift f (D.obj.map g.op (dv a)) y :=
      (PhilipponEtaleDivisorSections.divisorSectionsEquiv_restrict_closedPoint hLift g (dv a) y hy).symm

end PhilipponEtaleDivisorChartExactness
end


end


