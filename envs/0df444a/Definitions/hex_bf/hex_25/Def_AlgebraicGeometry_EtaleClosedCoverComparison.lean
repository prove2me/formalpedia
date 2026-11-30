-- Prove2me | Definitions.hex_bf.hex_25.Def_AlgebraicGeometry_EtaleClosedCoverComparison
-- name    : AlgebraicGeometry_EtaleClosedCoverComparison
-- status  : Definition
-- author  : @tomasz
-- created : 2026-11-28T10:47:06.044317+00:00
-- url     : https://prove2.me/theorems/bf25ccc8-0ea0-519b-8abd-edefa7f697fc
-- title:
--   Étale cohomology comparison for closed covers
-- statement:
--   Canonical restriction for constant coefficients is bijective when it is bijective on both closed pieces and their intersection.
-- source:
--   Stacks Project, Section 59.83, https://stacks.math.columbia.edu/tag/03SB.

import Definitions.hex_d0.hex_3d.Def_AlgebraicGeometry_EtaleCohomologyRestrictionComposition
import Definitions.hex_06.hex_f8.Def_AlgebraicGeometry_EtaleFiniteCohomologyBaseChange
import Definitions.hex_87.hex_32.Def_AlgebraicGeometry_EtaleModeledCech
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Data.Nat.Prime.Basic

noncomputable section

section

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits


namespace PhilipponExtComparison

universe u v u' v' w w'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (R : C ⥤ D) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  {Q : C} {P : D} (p : P ⟶ R.obj Q)

private theorem comparison_comp {M N : C} {n k m : ℕ} (x : Ext Q M n) (a : Ext M N k)
    (h : n + k = m) :
    comparison R p N m (x.comp a h) =
      (comparison R p M n x).comp (a.mapExactFunctor R) h := by
  change (Ext.mk₀ p).comp ((x.comp a h).mapExactFunctor R) (zero_add m) = _
  rw [Ext.mapExactFunctor_comp]
  exact (Ext.comp_assoc (Ext.mk₀ p) (x.mapExactFunctor R) (a.mapExactFunctor R)
    (zero_add n) h (by simpa using h)).symm

private theorem comparison_boundary {S : ShortComplex C} (hS : S.ShortExact)
    (n : ℕ) (x : Ext Q S.X₃ n) :
    comparison R p S.X₁ (n + 1) (x.comp hS.extClass rfl) =
      (comparison R p S.X₃ n x).comp (hS.map_of_exact R).extClass rfl := by
  rw [comparison_comp, Ext.mapExactFunctor_extClass]

/-- The comparison in the middle of a short exact sequence is bijective
when the comparisons for the outer objects are bijective in all degrees. -/
theorem comparison_bijective_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : ∀ n, Function.Bijective (comparison R p S.X₁ n))
    (h₃ : ∀ n, Function.Bijective (comparison R p S.X₃ n))
    (n : ℕ) : Function.Bijective (comparison R p S.X₂ n) := by
  let hT := hS.map_of_exact R
  let postC (d : ℕ) {U V : C} (a : U ⟶ V) := (Ext.mk₀ a).postcomp Q (add_zero d)
  let postD (d : ℕ) {U V : C} (a : U ⟶ V) := (Ext.mk₀ (R.map a)).postcomp P (add_zero d)
  have cf (d : ℕ) : (postD d S.f).comp (comparison R p S.X₁ d) =
      (comparison R p S.X₂ d).comp (postC d S.f) :=
    AddMonoidHom.ext (fun x => (comparison_post R p S.f d x).symm)
  have cg (d : ℕ) : (postD d S.g).comp (comparison R p S.X₂ d) =
      (comparison R p S.X₃ d).comp (postC d S.g) :=
    AddMonoidHom.ext (fun x => (comparison_post R p S.g d x).symm)
  have cd (d : ℕ) : (hT.extClass.postcomp P (rfl : d + 1 = d + 1)).comp (comparison R p S.X₃ d) =
      (comparison R p S.X₁ (d + 1)).comp (hS.extClass.postcomp Q rfl) :=
    AddMonoidHom.ext (fun x => (comparison_boundary R p hS d x).symm)
  cases n with
  | zero =>
      let _ : Mono S.f := hS.mono_f
      let _ : Mono (S.map R).f := hT.mono_f
      have eC : Function.Exact (postC 0 S.f) (postC 0 S.g) :=
        (ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₂' Q hS 0)
      have eD : Function.Exact (postD 0 S.f) (postD 0 S.g) :=
        (ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₂' P hT 0)
      refine ⟨?_, ?_⟩
      · apply (AddMonoidHom.ker_eq_bot_iff _).mp
        rw [AddSubgroup.eq_bot_iff_forall]
        intro x hx
        have hx' : comparison R p S.X₂ 0 x = 0 := hx
        have hcg := DFunLike.congr_fun (cg 0) x
        have hcf (y : Ext Q S.X₁ 0) := DFunLike.congr_fun (cf 0) y
        have hg : postC 0 S.g x = 0 := (h₃ 0).injective (by
          change postD 0 S.g (comparison R p S.X₂ 0 x) =
            comparison R p S.X₃ 0 (postC 0 S.g x) at hcg
          rw [← hcg, hx', map_zero, map_zero])
        obtain ⟨y, hy⟩ := (eC x).mp hg
        have he : postD 0 S.f (comparison R p S.X₁ 0 y) = 0 := by
          have hh := hcf y
          change postD 0 S.f (comparison R p S.X₁ 0 y) = comparison R p S.X₂ 0 (postC 0 S.f y) at hh
          rw [hh, hy, hx']
        have hz : comparison R p S.X₁ 0 y = 0 :=
          (Ext.postcomp_mk₀_injective_of_mono P (S.map R).f)
            (he.trans (map_zero (postD 0 S.f)).symm)
        have hy₀ : y = 0 := (h₁ 0).injective (hz.trans (map_zero _).symm)
        rw [← hy, hy₀, map_zero]
      · exact AddMonoidHom.surjective_of_surjective_of_surjective_of_injective
          (postC 0 S.f) (postC 0 S.g) (hS.extClass.postcomp Q (rfl : 0 + 1 = 1))
          (postD 0 S.f) (postD 0 S.g) (hT.extClass.postcomp P (rfl : 0 + 1 = 1))
          (comparison R p S.X₁ 0) (comparison R p S.X₂ 0)
          (comparison R p S.X₃ 0) (comparison R p S.X₁ 1) (cf 0) (cg 0) (cd 0)
          ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₃' Q hS 0 1 rfl))
          eD
          ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₃' P hT 0 1 rfl))
          (h₁ 0).2 (h₃ 0).2 (h₁ 1).1
  | succ d =>
      exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
        (hS.extClass.postcomp Q (rfl : d + 1 = d + 1)) (postC (d + 1) S.f) (postC (d + 1) S.g)
        (hS.extClass.postcomp Q (rfl : d + 1 + 1 = d + 2))
        (hT.extClass.postcomp P (rfl : d + 1 = d + 1)) (postD (d + 1) S.f) (postD (d + 1) S.g)
        (hT.extClass.postcomp P (rfl : d + 1 + 1 = d + 2))
        (comparison R p S.X₃ d) (comparison R p S.X₁ (d + 1)) (comparison R p S.X₂ (d + 1))
        (comparison R p S.X₃ (d + 1)) (comparison R p S.X₁ (d + 2)) (cd d) (cf (d + 1))
        (cg (d + 1)) (cd (d + 1))
        ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₁' Q hS d (d + 1) rfl))
        ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₂' Q hS (d + 1)))
        ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₃' Q hS (d + 1) (d + 2) rfl))
        ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₁' P hT d (d + 1) rfl))
        ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₂' P hT (d + 1)))
        ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₃' P hT (d + 1) (d + 2) rfl))
        (h₃ d).2 (h₁ (d + 1)) (h₃ (d + 1)) (h₁ (d + 2)).1

private def post {A : Type*} [Category* A] [Abelian A] [HasExt A]
    (Z : A) (n : ℕ) {U V : A} (a : U ⟶ V) :=
  (Ext.mk₀ a).postcomp Z (add_zero n)

private theorem post_comm {U V : C} (a : U ⟶ V) (n : ℕ) :
    (post P n (R.map a)).comp (comparison R p U n) =
      (comparison R p V n).comp (post Q n a) :=
  AddMonoidHom.ext (fun x => (comparison_post R p a n x).symm)

private theorem boundary_comm {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    ((hS.map_of_exact R).extClass.postcomp P (rfl : n + 1 = n + 1)).comp
        (comparison R p S.X₃ n) =
      (comparison R p S.X₁ (n + 1)).comp (hS.extClass.postcomp Q rfl) :=
  AddMonoidHom.ext (fun x => (comparison_boundary R p hS n x).symm)

/-- Comparison for the middle and right sheaves in a short exact sequence
implies comparison for the left sheaf in every degree. -/
theorem comparison_bijective_of_shortExact_left {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : ∀ n, Function.Bijective (comparison R p S.X₂ n))
    (h₃ : ∀ n, Function.Bijective (comparison R p S.X₃ n))
    (n : ℕ) : Function.Bijective (comparison R p S.X₁ n) := by
  let hT := hS.map_of_exact R
  cases n with
  | zero =>
    let : Mono S.f := hS.mono_f
    let : Mono (R.map S.f) := hT.mono_f
    exact AddMonoidHom.bijective_of_bijective_of_injective_of_left_exact
      (post Q 0 S.f) (post Q 0 S.g) (post P 0 (R.map S.f)) (post P 0 (R.map S.g))
      (comparison R p S.X₁ 0) (comparison R p S.X₂ 0) (comparison R p S.X₃ 0)
      (post_comm R p S.f 0) (post_comm R p S.g 0)
      ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₂' Q hS 0))
      ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₂' P hT 0))
      (h₂ 0) (h₃ 0).1
      (Ext.postcomp_mk₀_injective_of_mono Q S.f)
      (Ext.postcomp_mk₀_injective_of_mono P (R.map S.f))
  | succ n =>
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (post Q n S.g) (hS.extClass.postcomp Q (rfl : n + 1 = n + 1))
      (post Q (n + 1) S.f) (post Q (n + 1) S.g)
      (post P n (R.map S.g)) (hT.extClass.postcomp P (rfl : n + 1 = n + 1))
      (post P (n + 1) (R.map S.f)) (post P (n + 1) (R.map S.g))
      (comparison R p S.X₂ n) (comparison R p S.X₃ n)
      (comparison R p S.X₁ (n + 1)) (comparison R p S.X₂ (n + 1)) (comparison R p S.X₃ (n + 1))
      (post_comm R p S.g n) (boundary_comm R p hS n)
      (post_comm R p S.f (n + 1)) (post_comm R p S.g (n + 1))
      ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₃' Q hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₁' Q hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₂' Q hS (n + 1)))
      ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₃' P hT n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₁' P hT n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₂' P hT (n + 1)))
      (h₂ n).2 (h₃ n) (h₂ (n + 1)) (h₃ (n + 1)).1

end PhilipponExtComparison

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace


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

end PhilipponEtaleConstantDegreeZero

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponEtaleBaseChangeComparison (baseChange)
open PhilipponEtaleClosedPushforward (pushforward)
open PhilipponEtaleConstantDegreeZero (continuousSheaf)


namespace PhilipponEtaleClosedCover

universe u
variable {X Y Z : Scheme.{u}}
variable (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]

private def precompose (f : Y ⟶ Z) : C(Z, A) →+ C(Y, A) where
  toFun h := h.comp ⟨f, f.continuous⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem projection_naturality (f : Y ⟶ X) {U V : X.Etale} (g : U ⟶ V) :
    ((baseChange f).map g).left ≫ pullback.fst V.hom f =
      pullback.fst U.hom f ≫ g.left :=
  pullback.lift_fst _ _ _

private def pullbackAlong (i : Y ⟶ X) (j : Z ⟶ X) (a : Z ⟶ Y) (ha : a ≫ i = j)
    (W : X.Etale) : pullback W.hom j ⟶ pullback W.hom i :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ a)
    (by rw [Category.assoc, ha, pullback.condition])

@[reassoc (attr := simp)]
private theorem pullbackAlong_fst (i : Y ⟶ X) (j : Z ⟶ X) (a : Z ⟶ Y) (ha : a ≫ i = j)
    (W : X.Etale) : pullbackAlong i j a ha W ≫ pullback.fst W.hom i =
      pullback.fst W.hom j :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem pullbackAlong_snd (i : Y ⟶ X) (j : Z ⟶ X) (a : Z ⟶ Y) (ha : a ≫ i = j)
    (W : X.Etale) : pullbackAlong i j a ha W ≫ pullback.snd W.hom i =
      pullback.snd W.hom j ≫ a :=
  pullback.lift_snd _ _ _

private theorem pullbackAlong_naturality (i : Y ⟶ X) (j : Z ⟶ X) (a : Z ⟶ Y)
    (ha : a ≫ i = j) {U V : X.Etale} (g : U ⟶ V) :
    ((baseChange j).map g).left ≫ pullbackAlong i j a ha V =
      pullbackAlong i j a ha U ≫ ((baseChange i).map g).left := by
  have hs (f : Scheme.{u}) (r : f ⟶ X) :
      ((baseChange r).map g).left ≫ pullback.snd V.hom r = pullback.snd U.hom r :=
    pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackAlong_fst, projection_naturality, pullbackAlong_fst_assoc]
  · calc
      _ = pullback.snd U.hom j ≫ a := by
        rw [Category.assoc, pullbackAlong_snd, ← Category.assoc, hs]
      _ = _ := by rw [Category.assoc, hs, pullbackAlong_snd]

/-- Restriction between two direct images of the continuous coefficient
sheaves when their defining maps to the base factor. -/
def restrictionBetween (i : Y ⟶ X) (j : Z ⟶ X) (a : Z ⟶ Y) (ha : a ≫ i = j) :
    (pushforward i).obj (continuousSheaf Y A) ⟶ (pushforward j).obj (continuousSheaf Z A) :=
  ⟨{
    app W := AddCommGrpCat.ofHom (precompose A (pullbackAlong i j a ha W.unop))
    naturality {U V} f := by
      apply ConcreteCategory.hom_ext
      intro s
      change C(↥(pullback U.unop.hom i), A) at s
      apply ContinuousMap.ext
      intro x
      change s (((baseChange i).map f.unop).left (pullbackAlong i j a ha _ x)) =
        s (pullbackAlong i j a ha _ (((baseChange j).map f.unop).left x))
      exact congrArg s (congrArg (fun k : (_ : Scheme) ⟶ (_ : Scheme) => k x)
        (pullbackAlong_naturality i j a ha f.unop).symm)
  }⟩

theorem restriction_comp (i : Y ⟶ X) (j : Z ⟶ X) (a : Z ⟶ Y) (ha : a ≫ i = j) :
    restriction A i ≫ restrictionBetween A i j a ha = restriction A j := by
  apply Sheaf.hom_ext
  ext W s
  change C(W.unop.left, A) at s
  apply ContinuousMap.ext
  intro x
  change s (pullback.fst W.unop.hom i (pullbackAlong i j a ha W.unop x)) =
    s (pullback.fst W.unop.hom j x)
  rw [← Scheme.Hom.comp_apply, pullbackAlong_fst]

section Intersection

variable (i : Y ⟶ X) (j : Z ⟶ X) [IsClosedImmersion i] [IsClosedImmersion j]

private abbrev intersectionMap : pullback i j ⟶ X := pullback.fst i j ≫ i

private abbrev legLeft (W : X.Etale) :=
  pullbackAlong i (intersectionMap i j) (pullback.fst i j) rfl W

private abbrev legRight (W : X.Etale) :=
  pullbackAlong j (intersectionMap i j) (pullback.snd i j) pullback.condition.symm W

omit [IsClosedImmersion i] [IsClosedImmersion j] in
private theorem covers_after_baseChange (h : Set.range i ∪ Set.range j = Set.univ)
    (W : X.Etale) :
    Set.range (pullback.fst W.hom i) ∪ Set.range (pullback.fst W.hom j) = Set.univ := by
  rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst, ← Set.preimage_union]
  exact (congrArg (Set.preimage W.hom) h).trans Set.preimage_univ

private theorem exists_point_in_intersection (W : X.Etale)
    (x : ↥(pullback W.hom i)) (y : ↥(pullback W.hom j))
    (h : pullback.fst W.hom i x = pullback.fst W.hom j y) :
    ∃ t : ↥(pullback W.hom (intersectionMap i j)), legLeft i j W t = x ∧ legRight i j W t = y := by
  have hx := congrArg (fun f : pullback W.hom i ⟶ X => f x)
    (pullback.condition (f := W.hom) (g := i))
  have hy := congrArg (fun f : pullback W.hom j ⟶ X => f y)
    (pullback.condition (f := W.hom) (g := j))
  change W.hom (pullback.fst W.hom i x) = i (pullback.snd W.hom i x) at hx
  change W.hom (pullback.fst W.hom j y) = j (pullback.snd W.hom j y) at hy
  obtain ⟨s, hs, _⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback i j)
    (pullback.snd W.hom i x) (pullback.snd W.hom j y)
    (hx.symm.trans ((congrArg W.hom h).trans hy))
  obtain ⟨t, ht, _⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback W.hom (intersectionMap i j))
    (pullback.fst W.hom i x) s (hx.trans (congrArg i hs).symm)
  refine ⟨t, (pullback.fst W.hom i).isClosedEmbedding.injective ?_,
    (pullback.fst W.hom j).isClosedEmbedding.injective ?_⟩
  · rw [← Scheme.Hom.comp_apply, pullbackAlong_fst, ht]
  · rw [← Scheme.Hom.comp_apply, pullbackAlong_fst, ht, h]

omit [AddCommGroup A] [DiscreteTopology A] in
/-- Agreement on the scheme-theoretic intersection suffices to glue two
sections of the continuous coefficient sheaf over an étale object. -/
theorem exists_glued_section (h : Set.range i ∪ Set.range j = Set.univ) (W : X.Etale)
    (s : C(↥(pullback W.hom i), A)) (t : C(↥(pullback W.hom j), A))
    (hc : ∀ z : ↥(pullback W.hom (intersectionMap i j)), s (legLeft i j W z) = t (legRight i j W z)) :
    ∃ f : C(W.left, A), (∀ x, f (pullback.fst W.hom i x) = s x) ∧
      ∀ y, f (pullback.fst W.hom j y) = t y := by
  apply PhilipponClosedCoverContinuousMaps.exists_glue
    (pullback.fst W.hom i).isClosedEmbedding (pullback.fst W.hom j).isClosedEmbedding
    (covers_after_baseChange i j h W) s t
  intro x y hxy
  obtain ⟨z, h₁, h₂⟩ := exists_point_in_intersection i j W x y hxy
  simpa only [h₁, h₂] using hc z

private abbrev coeff {U : Scheme.{u}} (f : U ⟶ X) :=
  (pushforward f).obj (continuousSheaf U A)

private abbrev restrictionLeft :=
  restrictionBetween A i (intersectionMap i j) (pullback.fst i j) rfl

private abbrev restrictionRight :=
  restrictionBetween A j (intersectionMap i j) (pullback.snd i j) pullback.condition.symm

/-- The difference sequence for a pair of closed subschemes. -/
def differenceSequence :
    ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  ShortComplex.mk (biprod.lift (restriction A i) (restriction A j))
    (biprod.fst ≫ restrictionLeft A i j - biprod.snd ≫ restrictionRight A i j) (by
      simp [Preadditive.comp_sub, restriction_comp])

private abbrev sections (W : X.Etaleᵒᵖ) :=
  (sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj W

private instance (W : X.Etaleᵒᵖ) : (sections W).Additive where
  map_add := rfl

private instance (W : X.Etaleᵒᵖ) : PreservesBinaryBiproducts (sections W) :=
  preservesBinaryBiproducts_of_preservesBinaryProducts _

private abbrev sectionsPair (W : X.Etaleᵒᵖ) :
    (sections W).obj (coeff A i ⊞ coeff A j) ≅
      AddCommGrpCat.of (C(↥(pullback W.unop.hom i), A) × C(↥(pullback W.unop.hom j), A)) :=
  ((sections W).mapBiprod (coeff A i) (coeff A j)) ≪≫
    AddCommGrpCat.biprodIsoProd ((sections W).obj (coeff A i)) ((sections W).obj (coeff A j))

private theorem sectionsPair_fst (W : X.Etaleᵒᵖ) :
    (sectionsPair A i j W).hom ≫ AddCommGrpCat.ofHom (AddMonoidHom.fst _ _) =
      (sections W).map (biprod.fst : coeff A i ⊞ coeff A j ⟶ _) := by
  change (sectionsPair A i j W).hom ≫ AddCommGrpCat.ofHom
    (AddMonoidHom.fst ((sections W).obj (coeff A i)) ((sections W).obj (coeff A j))) = _
  rw [sectionsPair, Iso.trans_hom, Category.assoc, ← AddCommGrpCat.biprodIsoProd_inv_comp_fst,
    Iso.hom_inv_id_assoc, Functor.mapBiprod_hom, biprod.lift_fst]

private theorem sectionsPair_snd (W : X.Etaleᵒᵖ) :
    (sectionsPair A i j W).hom ≫ AddCommGrpCat.ofHom (AddMonoidHom.snd _ _) =
      (sections W).map (biprod.snd : coeff A i ⊞ coeff A j ⟶ _) := by
  change (sectionsPair A i j W).hom ≫ AddCommGrpCat.ofHom
    (AddMonoidHom.snd ((sections W).obj (coeff A i)) ((sections W).obj (coeff A j))) = _
  rw [sectionsPair, Iso.trans_hom, Category.assoc, ← AddCommGrpCat.biprodIsoProd_inv_comp_snd,
    Iso.hom_inv_id_assoc, Functor.mapBiprod_hom, biprod.lift_snd]

private theorem restrictions_apply (W : X.Etaleᵒᵖ) (s : C(W.unop.left, A)) :
    (sectionsPair A i j W).hom ((sections W).map (differenceSequence A i j).f s) =
      (precompose A (pullback.fst W.unop.hom i) s, precompose A (pullback.fst W.unop.hom j) s) := by
  apply Prod.ext
  · have e : (sections W).map (differenceSequence A i j).f ≫
        ((sectionsPair A i j W).hom ≫ AddCommGrpCat.ofHom (AddMonoidHom.fst _ _)) =
        (sections W).map (restriction A i) := by
      rw [sectionsPair_fst, ← Functor.map_comp]
      simp [differenceSequence]
    exact ConcreteCategory.congr_hom e s
  · have e : (sections W).map (differenceSequence A i j).f ≫
        ((sectionsPair A i j W).hom ≫ AddCommGrpCat.ofHom (AddMonoidHom.snd _ _)) =
        (sections W).map (restriction A j) := by
      rw [sectionsPair_snd, ← Functor.map_comp]
      simp [differenceSequence]
    exact ConcreteCategory.congr_hom e s

private theorem difference_apply (W : X.Etaleᵒᵖ)
    (s : (sections W).obj (coeff A i ⊞ coeff A j)) :
    (sections W).map (differenceSequence A i j).g s =
      precompose A (legLeft i j W.unop) ((sectionsPair A i j W).hom s).1 -
        precompose A (legRight i j W.unop) ((sectionsPair A i j W).hom s).2 := by
  change (sections W).map
      (biprod.fst ≫ restrictionLeft A i j - biprod.snd ≫ restrictionRight A i j) s = _
  rw [Functor.map_sub, Functor.map_comp, Functor.map_comp, ← sectionsPair_fst, ← sectionsPair_snd]
  rfl

private theorem mappedF_injective (h : Set.range i ∪ Set.range j = Set.univ) (W : X.Etaleᵒᵖ) :
    Function.Injective ((sections W).map (differenceSequence A i j).f) := by
  intro a b hab
  have he := congrArg ((sectionsPair A i j W).hom) hab
  change C(W.unop.left, A) at a b
  rw [restrictions_apply, restrictions_apply] at he
  apply ContinuousMap.ext
  intro x
  have hx : x ∈ Set.range (pullback.fst W.unop.hom i) ∪ Set.range (pullback.fst W.unop.hom j) :=
    (covers_after_baseChange i j h W.unop).symm ▸ Set.mem_univ x
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hx
  · exact congrArg (fun k => k.1 y) he
  · exact congrArg (fun k => k.2 y) he

private def sectionsKernel (h : Set.range i ∪ Set.range j = Set.univ) (W : X.Etaleᵒᵖ) :
    IsLimit ((KernelFork.ofι _ (differenceSequence A i j).zero).map (sections W)) := by
  let S := (differenceSequence A i j).map (sections W)
  have : Mono S.f := (AddCommGrpCat.mono_iff_injective S.f).mpr (mappedF_injective A i j h W)
  have hS : S.Exact := (ShortComplex.ab_exact_iff_function_exact S).mpr (by
    intro s
    constructor
    · intro hs
      have hd := difference_apply A i j W s
      change S.g s = 0 at hs
      change S.g s = _ at hd
      rw [hs, eq_comm, sub_eq_zero] at hd
      obtain ⟨a, px, py⟩ := exists_glued_section A i j h W.unop
        ((sectionsPair A i j W).hom s).1 ((sectionsPair A i j W).hom s).2
        (fun z => congrArg (fun f : C(↥(pullback W.unop.hom (intersectionMap i j)), A) => f z) hd)
      refine ⟨a, (AddCommGrpCat.mono_iff_injective (sectionsPair A i j W).hom).mp
        inferInstance ?_⟩
      change (sectionsPair A i j W).hom ((sections W).map (differenceSequence A i j).f a) = _
      rw [restrictions_apply]
      exact Prod.ext (ContinuousMap.ext px) (ContinuousMap.ext py)
    · rintro ⟨a, rfl⟩
      exact ConcreteCategory.congr_hom S.zero a)
  exact hS.fIsKernel

private theorem epi_difference : Epi (differenceSequence A i j).g := by
  let S := differenceSequence A i j
  apply (Sheaf.isLocallySurjective_iff_epi' (J := X.smallEtaleTopology)
    AddCommGrpCat.{u} S.g).mp
  constructor
  intro W s
  let p := pullback.fst W.hom (intersectionMap i j)
  have hclosed : IsClosedImmersion p := inferInstanceAs (IsClosedImmersion
    (pullback.fst W.hom (pullback.fst i j ≫ i)))
  change C(↥(pullback W.hom (intersectionMap i j)), A) at s
  choose U hU hx a ha using fun x : W.left =>
    PhilipponClosedCoverContinuousMaps.exists_open_constant p.isClosedEmbedding s x
  let D (x : W.left) : W.left.Opens := ⟨U x, hU x⟩
  let V (x : W.left) := Scheme.Etale.mk ((D x).ι ≫ W.hom)
  let f (x : W.left) : V x ⟶ W := MorphismProperty.Over.homMk (D x).ι rfl trivial
  have hc : Sieve.ofArrows V f ∈ X.smallEtaleTopology W :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
      (Set.eq_univ_iff_forall.mpr fun x => Set.mem_iUnion.mpr ⟨x, ⟨⟨x, hx x⟩, rfl⟩⟩)
  apply X.smallEtaleTopology.superset_covering _ hc
  apply (Sieve.generate_le_iff _ _).mpr
  rintro _ _ ⟨x⟩
  let b := (sectionsPair A i j (op W)).inv (ContinuousMap.const _ (a x), 0)
  have hb : (sectionsPair A i j (op W)).hom b = (ContinuousMap.const _ (a x), 0) := by
    exact ConcreteCategory.congr_hom (sectionsPair A i j (op W)).inv_hom_id _
  refine ⟨S.X₂.obj.map (f x).op b, ?_⟩
  rw [NatTrans.naturality_apply]
  change S.X₃.obj.map (f x).op ((sections (op W)).map (differenceSequence A i j).g b) = _
  rw [difference_apply, hb]
  apply ContinuousMap.ext
  intro y
  let z := ((baseChange (intersectionMap i j)).map (f x)).left y
  have hz : p z ∈ U x := by
    have e := congrArg (fun k : (_ : Scheme) ⟶ (_ : Scheme) => k y)
      (projection_naturality (intersectionMap i j) (f x))
    change p z = ((D x).ι) (pullback.fst (V x).hom (intersectionMap i j) y) at e
    rw [e]
    exact (pullback.fst (V x).hom (intersectionMap i j) y).property
  change a x - (0 : A) = s z
  rw [sub_zero, ha x _ hz]

/-- The restriction and difference maps give a short exact sequence for a
cover by closed subschemes on the small étale site. -/
theorem differenceSequence_shortExact (h : Set.range i ∪ Set.range j = Set.univ) :
    (differenceSequence A i j).ShortExact := by
  let S := differenceSequence A i j
  let F := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}
  let c := KernelFork.ofι S.f S.zero
  have hc : IsLimit c := by
    apply isLimitOfReflects F
    apply evaluationJointlyReflectsLimits
    intro W
    change IsLimit ((sections W).mapCone c)
    exact (c.isLimitMapConeEquiv (sections W)).symm (sectionsKernel A i j h W)
  exact ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel hc)
    (mono_of_isLimit_fork hc) (epi_difference A i j)

end Intersection

end PhilipponEtaleClosedCover

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open AlgebraicGeometry CategoryTheory
open PhilipponEtalePrimeTorsionComparison (restrict)
open PhilipponEtaleSmallSite (pullbackSheaves)

namespace PhilipponEtaleComparisonRetract

universe u

private abbrev Ab (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private theorem restrict_map {X Y : Scheme.{u}} (f : Y ⟶ X) {F G : Ab X}
    (a : F ⟶ G) (q : ℕ) (x : F.H q) :
    restrict f G q (Sheaf.H.map a q x) =
      Sheaf.H.map ((pullbackSheaves f).map a) q (restrict f F q x) := by
  unfold restrict
  exact PhilipponExtComparison.comparison_post (pullbackSheaves f) _ a q x

/-- A coefficient retract inherits the étale cohomology comparison. -/
theorem bijective_restrict_of_retract {X Y : Scheme.{u}} (f : Y ⟶ X) {F G : Ab X}
    (i : F ⟶ G) (r : G ⟶ F) (hr : i ≫ r = 𝟙 F) (q : ℕ)
    (h : Function.Bijective (restrict f G q)) : Function.Bijective (restrict f F q) := by
  let L := pullbackSheaves f
  have hF : Function.LeftInverse (Sheaf.H.map r q) (Sheaf.H.map i q) := by
    intro x
    rw [← Sheaf.H.map_comp_apply, hr, Sheaf.H.map_id_apply]
  have hG : Function.LeftInverse (Sheaf.H.map (L.map r) q) (Sheaf.H.map (L.map i) q) := by
    intro x
    rw [← Sheaf.H.map_comp_apply, ← L.map_comp, hr, L.map_id, Sheaf.H.map_id_apply]
  constructor
  · intro x y hxy
    apply hF.injective
    apply h.injective
    rw [restrict_map, restrict_map, hxy]
  · intro y
    obtain ⟨x, hx⟩ := h.surjective (Sheaf.H.map (L.map i) q y)
    refine ⟨Sheaf.H.map r q x, ?_⟩
    rw [restrict_map, hx]
    exact hG y

end PhilipponEtaleComparisonRetract

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open PhilipponEtaleClosedCover (differenceSequence differenceSequence_shortExact)
open PhilipponEtaleClosedPushforward (pushforward)
open PhilipponEtaleComparisonRetract (bijective_restrict_of_retract)
open PhilipponEtaleConstantDegreeZero (constantSheafIso continuousSheaf)
open PhilipponEtalePrimeTorsionComparison (restrict)
open PhilipponEtaleSmallSite (pullbackSheaves)


namespace PhilipponEtaleClosedCoverComparison

universe u

private abbrev constant (X : Scheme.{u}) (A : Type u) [AddCommGroup A] :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of A)

/-- Canonical étale comparison for constant coefficients descends from
two closed pieces and their scheme-theoretic intersection. -/
theorem bijective_restrict_of_closed_cover
    {X T Y Z : Scheme.{u}} (a : T ⟶ X) (i : Y ⟶ X) (j : Z ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j] (h : Set.range i ∪ Set.range j = Set.univ)
    (A : Type u) [AddCommGroup A]
    (hY : ∀ q, Function.Bijective (restrict (pullback.snd a i) (constant Y A) q))
    (hZ : ∀ q, Function.Bijective (restrict (pullback.snd a j) (constant Z A) q))
    (hI : ∀ q, Function.Bijective
      (restrict (pullback.snd a (pullback.fst i j ≫ i)) (constant (pullback i j) A) q))
    (q : ℕ) : Function.Bijective (restrict a (constant X A) q) := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let S := differenceSequence A i j
  let L := pullbackSheaves a
  have push {W : Scheme.{u}} (p : W ⟶ X) [IsFinite p]
      (hp : ∀ n, Function.Bijective (restrict (pullback.snd a p) (constant W A) n)) (n : ℕ) :
      Function.Bijective (restrict a ((pushforward p).obj (continuousSheaf W A)) n) := by
    let e := constantSheafIso W A
    apply (PhilipponEtaleFiniteCohomologyBaseChange.bijective_restrict_directImage_iff
      a p (pullback.fst a p) (pullback.snd a p) (IsPullback.of_hasPullback a p)
      (continuousSheaf W A) n).mpr
    exact bijective_restrict_of_retract (pullback.snd a p) e.inv e.hom e.inv_hom_id n (hp n)
  have h₂ (n : ℕ) : Function.Bijective (restrict a S.X₂ n) := by
    let F := (pushforward i).obj (continuousSheaf Y A)
    let G := (pushforward j).obj (continuousSheaf Z A)
    have hp := push i hY
    have hp' := push j hZ
    change Function.Bijective (restrict a (F ⊞ G) n)
    unfold restrict at hp hp' ⊢
    exact PhilipponExtComparison.comparison_bijective_of_shortExact L _
      (ShortComplex.Splitting.ofHasBinaryBiproduct F G).shortExact hp hp' n
  have h₃ : ∀ n, Function.Bijective (restrict a S.X₃ n) :=
    push (pullback.fst i j ≫ i) hI
  have h₁ : Function.Bijective (restrict a S.X₁ q) := by
    unfold restrict at h₂ h₃ ⊢
    exact PhilipponExtComparison.comparison_bijective_of_shortExact_left L _
      (differenceSequence_shortExact A i j h) h₂ h₃ q
  let e := constantSheafIso X A
  exact bijective_restrict_of_retract a e.hom e.inv e.hom_inv_id q h₁

end PhilipponEtaleClosedCoverComparison

end

end


