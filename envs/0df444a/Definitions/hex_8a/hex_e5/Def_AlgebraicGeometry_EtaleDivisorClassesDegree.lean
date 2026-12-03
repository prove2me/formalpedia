-- Prove2me | Definitions.hex_8a.hex_e5.Def_AlgebraicGeometry_EtaleDivisorClassesDegree
-- name    : AlgebraicGeometry_EtaleDivisorClassesDegree
-- status  : Definition
-- author  : @tomasz
-- created : 2026-12-02T22:20:14.02674+00:00
-- url     : https://prove2.me/theorems/8ae5e84f-31eb-5afe-b904-37f488b99acd
-- title:
--   Divisor classes in étale cohomology
-- statement:
--   The étale divisor sheaf has finitely supported point coefficients in degree zero. A vanishing sum on principal divisors gives a surjective degree map.
-- source:
--   Stacks Project, Theorem 59.68.1 and Section 33.44, https://stacks.math.columbia.edu/tag/03RH.

import Definitions.hex_d0.hex_3d.Def_AlgebraicGeometry_EtaleCohomologyRestrictionComposition
import Definitions.hex_7a.hex_83.Def_AlgebraicGeometry_EtaleFieldUnitsGalois
import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Definitions.hex_45.hex_56.Def_AlgebraicGeometry_EtaleTwoAffineFilteredCohomology
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Theorems.hex_b6.hex_eb.Thm_AlgebraicGeometry_Scheme_exists_etale_H_zero_preimage_of_filtered_coefficients
import Theorems.hex_69.hex_e5.Thm_AlgebraicGeometry_Scheme_exists_finite_coproduct_strictlyHenselian_of_finite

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

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open PhilipponEtaleAcyclicCohomology (isTerminal)
open PhilipponEtaleAffineSections (sectionsAt)
open PhilipponEtaleCurveDivisorReduction
open PhilipponEtaleDivisorSections (closedPointsEquivSigmaFiber divisorSectionsByFiber
  divisorSectionsByFiber_inclusion divisorSectionsEquiv divisorSectionsEquiv_apply
  summandSectionsEquiv summandSectionsEquiv_restrict)
open PhilipponEtaleTwoAffineFilteredSections (AffineLifting preservesFilteredColimits_functorH)
open PhilipponKummerSequence (units)

noncomputable section

namespace PhilipponEtaleGlobalDivisorClasses

universe u

private abbrev H (X : Scheme.{u}) := Sheaf.functorH X.smallEtaleTopology 0

private def terminalFiberPoint (X : Scheme.{u}) (x : closedPoints X) : (𝟙 X : X ⟶ X).fiber x.val :=
  ((𝟙 X : X ⟶ X).fiberHomeo x.val).symm ⟨x.val, rfl⟩

private theorem eq_terminalFiberPoint (X : Scheme.{u}) (x : closedPoints X)
    (z : (𝟙 X : X ⟶ X).fiber x.val) : z = terminalFiberPoint X x := by
  apply ((𝟙 X : X ⟶ X).fiberHomeo x.val).injective
  rw [terminalFiberPoint, Homeomorph.apply_symm_apply]
  exact Subtype.ext (((𝟙 X : X ⟶ X).fiberHomeo x.val) z).property

/-- Evaluating a section of a closed-point summand at its unique point gives an integer. -/
def summandDegreeZeroEquiv (X : Scheme.{u}) (x : closedPoints X) :
    (divisorSummand X x).H 0 ≃+ ℤ := by
  let Z := (𝟙 X : X ⟶ X).fiber x.val
  let z : Z := terminalFiberPoint X x
  let ev : (Z → ℤ) ≃+ ℤ :=
    { toFun := fun f => f z
      invFun := fun n _ => n
      left_inv := fun f => funext fun y => congrArg f (eq_terminalFiberPoint X x y).symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact (Sheaf.H.equiv₀ _ (isTerminal X)).trans ((summandSectionsEquiv (𝟙 X) x).trans ev)

/-- Restriction of a global étale section to a chart. -/
def restrictGlobal {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) : F.H 0 →+ (sectionsAt f).obj F :=
  (F.obj.map ((isTerminal X).from (Scheme.Etale.mk f)).op).hom.comp
    (Sheaf.H.equiv₀ F (isTerminal X)).toAddMonoidHom

theorem restrictGlobal_naturality {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f]
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (a : F ⟶ G) (s : F.H 0) :
    restrictGlobal f G (Sheaf.H.map a 0 s) = (sectionsAt f).map a (restrictGlobal f F s) := by
  let k := (isTerminal X).from (Scheme.Etale.mk f)
  change G.obj.map k.op (Sheaf.H.equiv₀ G (isTerminal X) (Sheaf.H.map a 0 s)) =
    a.hom.app (op (Scheme.Etale.mk f)) (F.obj.map k.op (Sheaf.H.equiv₀ F (isTerminal X) s))
  rw [← Sheaf.H.equiv₀_naturality]
  exact (NatTrans.naturality_apply a.hom _ _).symm

private theorem summand_restrictGlobal {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f]
    [LocallyQuasiFinite f] (x : closedPoints X) (s : (divisorSummand X x).H 0)
    (z : f.fiber x.val) :
    summandSectionsEquiv f x (restrictGlobal f (divisorSummand X x) s) z =
      summandDegreeZeroEquiv X x s := by
  let k : Scheme.Etale.mk f ⟶ Scheme.Etale.mk (𝟙 X) := (isTerminal X).from (Scheme.Etale.mk f)
  let : LocallyQuasiFinite (Scheme.Etale.mk f).hom := inferInstanceAs (LocallyQuasiFinite f)
  let : LocallyQuasiFinite (Scheme.Etale.mk (𝟙 X)).hom := inferInstanceAs (LocallyQuasiFinite (𝟙 X))
  let b := Sheaf.H.equiv₀ (divisorSummand X x) (isTerminal X) s
  change summandSectionsEquiv f x ((divisorSummand X x).obj.map k.op b) z = _
  refine (summandSectionsEquiv_restrict k x b z).trans ?_
  change summandSectionsEquiv (𝟙 X) x b _ =
    summandSectionsEquiv (𝟙 X) x b (terminalFiberPoint X x)
  exact congrArg (summandSectionsEquiv (𝟙 X) x b) (eq_terminalFiberPoint X x _)

private abbrev Div (X : Scheme.{u}) := closedPoints X →₀ ℤ

private def integerDown : ULift.{u} ℤ ≃+ ℤ :=
  ULift.ringEquiv.toAddEquiv

private def integerCofan (I : Type u) :
    Cofan (fun _ : I => AddCommGrpCat.of (ULift.{u} ℤ)) :=
  Cofan.mk (AddCommGrpCat.of (I →₀ ℤ)) fun i =>
    AddCommGrpCat.ofHom ((Finsupp.singleAddHom i).comp integerDown.toAddMonoidHom)

private def integerCofanIsColimit (I : Type u) : IsColimit (integerCofan I) := by
  let B := fun _ : I => AddCommGrpCat.of (ULift.{u} ℤ)
  let component (t : Cofan B) (x : I) : ℤ →+ t.pt :=
    (t.inj x).hom.comp integerDown.symm.toAddMonoidHom
  refine Cofan.IsColimit.mk _ (fun t => AddCommGrpCat.ofHom (Finsupp.liftAddHom (component t))) ?_ ?_
  · intro t x
    apply ConcreteCategory.hom_ext
    intro a
    change Finsupp.liftAddHom (component t) (Finsupp.single x a.down) = t.inj x a
    exact Finsupp.liftAddHom_apply_single (component t) x _
  · intro t m hm
    change AddCommGrpCat.ofHom m.hom = AddCommGrpCat.ofHom (Finsupp.liftAddHom (component t))
    congr 1
    apply Finsupp.addHom_ext
    intro x n
    refine Eq.trans ?_ (Finsupp.liftAddHom_apply_single (component t) x n).symm
    exact congrArg (fun a : B x ⟶ t.pt => a (ULift.up n)) (hm x)

private def summandIso (X : Scheme.{u}) :
    Discrete.functor ((H X).obj ∘ divisorSummand X) ≅
      Discrete.functor (fun _ : closedPoints X => AddCommGrpCat.of (ULift.{u} ℤ)) :=
  Discrete.natIso fun x =>
    ((summandDegreeZeroEquiv X x.as).trans integerDown.symm).toAddCommGrpIso

private def divisorCofan (X : Scheme.{u}) : Cofan ((H X).obj ∘ divisorSummand X) :=
  (Cocone.precompose (summandIso X).hom).obj (integerCofan (closedPoints X))

private def divisorCofanIsColimit (X : Scheme.{u}) : IsColimit (divisorCofan X) :=
  (IsColimit.precomposeHomEquiv (summandIso X) _).symm (integerCofanIsColimit (closedPoints X))

variable {X : Scheme.{u}} [X.IsSeparated] (hLift : AffineLifting.{u})
  (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hCover : U ⊔ V = ⊤)

private def mappedDivisorCofanIsColimit : IsColimit
    (Cofan.mk ((H X).obj (divisorSheaf X)) (fun x => (H X).map (divisorInclusion X x)) :
      Cofan ((H X).obj ∘ divisorSummand X)) := by
  let : PreservesFilteredColimitsOfSize.{u, u} (H X) :=
    preservesFilteredColimits_functorH hLift U V hU hV hCover 0
  exact isColimit_mapDivisorCofan X (H X)

/-- The global sections of the étale divisor sheaf are finitely supported integer divisors. -/
def globalDivisorEquiv : (divisorSheaf X).H 0 ≃+ (closedPoints X →₀ ℤ) :=
  ((mappedDivisorCofanIsColimit hLift U V hU hV hCover).coconePointUniqueUpToIso
    (divisorCofanIsColimit X)).addCommGroupIsoToAddEquiv

/-- The global divisor equivalence sends a section supported at one point
to the divisor with just that coefficient. -/
theorem globalDivisorEquiv_inclusion (x : closedPoints X) (a : (divisorSummand X x).H 0) :
    globalDivisorEquiv hLift U V hU hV hCover (Sheaf.H.map (divisorInclusion X x) 0 a) =
      Finsupp.single x (summandDegreeZeroEquiv X x a) :=
  congrArg (fun k : (H X).obj (divisorSummand X x) ⟶ AddCommGrpCat.of (Div X) => k a)
    ((mappedDivisorCofanIsColimit hLift U V hU hV hCover).comp_coconePointUniqueUpToIso_hom
      (divisorCofanIsColimit X) ⟨x⟩)

/-- On each closed fiber of an affine chart, the restricted global divisor
has the coefficient of the base point. -/
theorem globalDivisorEquiv_restrict {Y : Scheme.{u}} [IsAffine Y] [JacobsonSpace X]
    (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] [QuasiCompact f]
    (s : (divisorSheaf X).H 0) (x : closedPoints X) (z : f.fiber x.val) :
    divisorSectionsEquiv hLift f (restrictGlobal f (divisorSheaf X) s)
      (closedPointsEquivSigmaFiber f ⟨x, z⟩) = globalDivisorEquiv hLift U V hU hV hCover s x := by
  classical
  rw [divisorSectionsEquiv_apply]
  let e := globalDivisorEquiv hLift U V hU hV hCover
  let ev : (f.fiber x.val → ℤ) →+ ℤ :=
    { toFun := fun g => g z, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let l : (closedPoints X →₀ ℤ) →+ ℤ := ev.comp
    ((DFinsupp.evalAddMonoidHom x).comp ((divisorSectionsByFiber hLift f).toAddMonoidHom.comp
      ((restrictGlobal f (divisorSheaf X)).comp e.symm.toAddMonoidHom)))
  have hl : l = Finsupp.applyAddHom x := by
    apply Finsupp.addHom_ext
    intro y n
    let b := (summandDegreeZeroEquiv X y).symm n
    have hb : e.symm (Finsupp.single y n) = Sheaf.H.map (divisorInclusion X y) 0 b := by
      apply e.injective
      rw [e.apply_symm_apply, globalDivisorEquiv_inclusion]
      exact congrArg (Finsupp.single y) ((summandDegreeZeroEquiv X y).apply_symm_apply n).symm
    change divisorSectionsByFiber hLift f
      (restrictGlobal f (divisorSheaf X) (e.symm (Finsupp.single y n))) x z = Finsupp.single y n x
    rw [hb, restrictGlobal_naturality, divisorSectionsByFiber_inclusion]
    by_cases h : y = x
    · subst y
      rw [DFinsupp.single_eq_same, Finsupp.single_eq_same, summand_restrictGlobal]
      exact (summandDegreeZeroEquiv X x).apply_symm_apply n
    · rw [DFinsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne' h]
      rfl
  have hl' := congrArg (fun k : (closedPoints X →₀ ℤ) →+ ℤ => k (e s)) hl
  change divisorSectionsByFiber hLift f
    (restrictGlobal f (divisorSheaf X) (e.symm (e s))) x z = e s x at hl'
  rwa [e.symm_apply_apply] at hl'

/-- Restriction reads the coefficient of a closed point of the chart at its image. -/
theorem globalDivisorEquiv_restrict_closedPoint {Y : Scheme.{u}} [IsAffine Y] [JacobsonSpace X]
    (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] [QuasiCompact f]
    (s : (divisorSheaf X).H 0) (y : closedPoints Y) :
    divisorSectionsEquiv hLift f (restrictGlobal f (divisorSheaf X) s) y =
      globalDivisorEquiv hLift U V hU hV hCover s
        ⟨f y.val, f.closePoints_subset_preimage_closedPoints y.property⟩ := by
  obtain ⟨⟨x, z⟩, rfl⟩ := (closedPointsEquivSigmaFiber f).surjective y
  refine (globalDivisorEquiv_restrict hLift U V hU hV hCover f s x z).trans ?_
  congr 1
  apply Subtype.ext
  exact (f.fiberHomeo x.val z).property.symm

end PhilipponEtaleGlobalDivisorClasses
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open PhilipponEtaleCurveDivisorReduction (divisorSheaf)
open PhilipponEtaleGlobalDivisorClasses (globalDivisorEquiv)
open PhilipponEtaleTwoAffineFilteredSections (AffineLifting)
open PhilipponKummerSequence (units)

noncomputable section

namespace PhilipponEtaleDivisorDegree

universe u
variable {X : Scheme.{u}}

/-- Sum of the coefficients of a divisor. On a curve over an algebraically
closed field, every closed point has residue field degree one. -/
def divisorDegree : (closedPoints X →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

@[simp] theorem divisorDegree_single (p : closedPoints X) (n : ℤ) :
    divisorDegree (Finsupp.single p n) = n :=
  Finsupp.liftAddHom_apply_single _ _ _

private abbrev Ab (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private abbrev integers (X : Scheme.{u}) : Ab X :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))

variable [X.IsSeparated] (hLift : AffineLifting.{u}) (U V : X.Opens)
  (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hCover : U ⊔ V = ⊤)
  {G : Ab X} {ι : units X ⟶ G} {v : G ⟶ divisorSheaf X} {hz : ι ≫ v = 0}
  (hs : (ShortComplex.mk ι v hz).ShortExact)

/-- The divisor class in first étale cohomology is the boundary in the
divisor exact sequence. -/
def classMap : (closedPoints X →₀ ℤ) →+ (units X).H 1 :=
  (hs.extClass.postcomp (integers X) (show 0 + 1 = 1 from rfl)).comp
    (globalDivisorEquiv hLift U V hU hV hCover).symm.toAddMonoidHom

/-- When the generic units have zero first cohomology, divisor classes
present first cohomology of units as the quotient by principal divisors. -/
theorem classMap_spec (hG : Subsingleton (G.H 1)) :
    Function.Surjective (classMap hLift U V hU hV hCover hs) ∧
      Function.Exact
        ((globalDivisorEquiv hLift U V hU hV hCover).toAddMonoidHom.comp (Sheaf.H.map v 0))
        (classMap hLift U V hU hV hCover hs) := by
  let e := globalDivisorEquiv hLift U V hU hV hCover
  constructor
  · intro c
    obtain ⟨d, hd⟩ := Ext.covariant_sequence_exact₁ (integers X) hs c
      (hG.elim _ 0) (show 0 + 1 = 1 from rfl)
    refine ⟨e d, ?_⟩
    change (e.symm (e d)).comp hs.extClass (show 0 + 1 = 1 from rfl) = c
    rw [AddEquiv.symm_apply_apply, hd]
  · intro d
    let b := hs.extClass.postcomp (integers X) (show 0 + 1 = 1 from rfl)
    have he : Function.Exact (Sheaf.H.map v 0) b :=
      (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' (integers X) hs 0 1 (by decide))
    change b (e.symm d) = 0 ↔ d ∈ Set.range (fun x => e (Sheaf.H.map v 0 x))
    rw [he]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, e.apply_eq_iff_eq_symm_apply.mpr hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, e.apply_eq_iff_eq_symm_apply.mp hx⟩

/-- A degree-zero image for principal divisors gives a surjective degree
map on the first cohomology of units. -/
theorem exists_degreeMap (hG : Subsingleton (G.H 1)) (p : closedPoints X)
    (hprincipal : ∀ z : G.H 0, divisorDegree
      (globalDivisorEquiv hLift U V hU hV hCover (Sheaf.H.map v 0 z)) = 0) :
    ∃ d : (units X).H 1 →+ ℤ, Function.Surjective d ∧
      d.comp (classMap hLift U V hU hV hCover hs) = divisorDegree := by
  let c := classMap hLift U V hU hV hCover hs
  obtain ⟨hc, he⟩ := classMap_spec hLift U V hU hV hCover hs hG
  have hker : c.ker ≤ (divisorDegree (X := X)).ker := by
    intro x hx
    obtain ⟨z, rfl⟩ := (he x).mp hx
    exact hprincipal z
  let d := c.liftOfSurjective hc ⟨divisorDegree, hker⟩
  have hd : d.comp c = divisorDegree := AddMonoidHom.liftOfRightInverse_comp ..
  refine ⟨d, ?_, hd⟩
  intro n
  refine ⟨c (Finsupp.single p n), ?_⟩
  change (d.comp c) (Finsupp.single p n) = n
  rw [hd, divisorDegree_single]

end PhilipponEtaleDivisorDegree
end

end


end


