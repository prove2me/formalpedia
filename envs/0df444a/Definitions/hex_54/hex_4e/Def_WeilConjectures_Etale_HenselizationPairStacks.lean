-- Prove2me | Definitions.hex_54.hex_4e.Def_WeilConjectures_Etale_HenselizationPairStacks
-- name    : WeilConjectures_Etale_HenselizationPairStacks
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:41.979196+00:00
-- url     : https://prove2.me/theorems/544e7a9a-f5cc-59b3-841c-fef4e0a31c54
-- title:
--   The henselization of a pair via étale algebras with $A/I\cong B/IB$
-- statement:
--   Let $A$ be a ring and $I$ an ideal (universe $u$).
--   - Algebraic part: for $\varphi:A\to B$ étale with a section $\sigma:B\to A/I$ over $A$, some $b\in B$ with $\sigma(b)=1$ makes $\ker(B[1/b]\to A/I)=I\,B[1/b]$ (`exists_away_ker_eq`, `awayLift`, `ker_awayLift`); $\ker\sigma=IB$ is equivalent to $A/I\to B/IB$ being bijective.
--   - `PairArrow I`: étale $A$-algebras $B$ with an $A$-algebra map $\sigma:B\to A/I$ (a filtered, essentially small category; instances), with forgetful diagram `pairArrowDiagram I`; `φ`, `σ` the two structure maps.
--   - `stacksProp I`: those with $A/I\to B/IB$ bijective; `away`, `toAway` localize to reach this subcategory, and `StacksNbhd I` with inclusion `stacksNbhdι I` is final and filtered (instances).
--   - The henselization is the colimit over `PairArrow I`, hence over `StacksNbhd I`, the description of the Stacks Project.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02): henselization of a pair as a filtered colimit of étale algebras, p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_01.Def_WeilConjectures_Etale_HenselianPair
import Definitions.hex_ad.hex_cf.Def_WeilConjectures_Etale_HenselizationKanExtension

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The henselization of a pair via étale algebras with $A/I\cong B/IB$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

open private largeIndexEquiv from Definitions.hex_ad.hex_cf.Def_WeilConjectures_Etale_HenselizationKanExtension

universe u

section Algebraic

variable {A B : Type u} [CommRing A] [CommRing B] (I : Ideal A)

theorem exists_away_ker_eq (φ : A →+* B) (hφ : φ.Etale) (σ : B →+* A ⧸ I)
    (hσ : σ.comp φ = Ideal.Quotient.mk I) :
    ∃ b : B, σ b = 1 ∧ ∀ x : B, σ x = 0 → x * b ∈ I.map φ := by
  algebraize [φ]
  let J := I.map (algebraMap A B)
  have hJ : J ≤ RingHom.ker σ := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change σ (φ a) = 0
    rw [← RingHom.comp_apply, hσ, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  let σbar : B ⧸ J →ₐ[A ⧸ I] A ⧸ I :=
    { Ideal.Quotient.lift J σ (fun x hx ↦ hJ hx) with
      commutes' := fun r ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        change Ideal.Quotient.lift J σ _ (algebraMap (A ⧸ I) (B ⧸ J) (Ideal.Quotient.mk I a)) = _
        rw [Ideal.Quotient.algebraMap_quotient_map_quotient, Ideal.Quotient.lift_mk]
        change σ (φ a) = _
        rw [← RingHom.comp_apply, hσ]
        rfl }
  have : Algebra.Etale (A ⧸ I) (B ⧸ J) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).symm
  obtain ⟨e, he, hker⟩ := HenselPair.exists_isIdempotentElem_ker_eq σbar
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (1 - e)
  have hσe : σbar e = 0 := by
    have : e ∈ RingHom.ker σbar.toRingHom := hker ▸ Ideal.subset_span rfl
    exact this
  have hσb : σ b = σbar (Ideal.Quotient.mk J b) := (Ideal.Quotient.lift_mk _ _ _).symm
  refine ⟨b, ?_, fun x hx ↦ ?_⟩
  · rw [hσb, hb, map_sub, map_one, hσe, sub_zero]
  · have hx' : Ideal.Quotient.mk J x ∈ RingHom.ker σbar.toRingHom := by
      change σbar (Ideal.Quotient.mk J x) = 0
      exact (Ideal.Quotient.lift_mk _ _ _).trans hx
    rw [hker, Ideal.mem_span_singleton'] at hx'
    obtain ⟨y, hy⟩ := hx'
    have h0 : Ideal.Quotient.mk J (x * b) = 0 := by
      rw [map_mul, hb, ← hy, mul_assoc, mul_sub, mul_one, he.eq, sub_self, mul_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0

/-- The extension of `σ : B → A/I` to the localization `B[1/b]` when `σ b = 1`. -/
noncomputable abbrev awayLift (σ : B →+* A ⧸ I) (b : B) (hb : σ b = 1) :
    Localization.Away b →+* A ⧸ I :=
  IsLocalization.Away.lift b (g := σ) (by rw [hb]; exact isUnit_one)

lemma awayLift_algebraMap (σ : B →+* A ⧸ I) (b : B) (hb : σ b = 1) (x : B) :
    awayLift I σ b hb (algebraMap B (Localization.Away b) x) = σ x :=
  IsLocalization.Away.lift_eq b _ x

theorem ker_awayLift (φ : A →+* B) (σ : B →+* A ⧸ I) (hσ : σ.comp φ = Ideal.Quotient.mk I)
    (b : B) (hb1 : σ b = 1) (hb : ∀ x : B, σ x = 0 → x * b ∈ I.map φ) :
    RingHom.ker (awayLift I σ b hb1) =
      I.map ((algebraMap B (Localization.Away b)).comp φ) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers b) z
    have hs : σ s = 1 := by
      obtain ⟨n, hn⟩ := s.2
      rw [← hn, map_pow, hb1, one_pow]
    have hx : σ x = 0 := by
      have h := IsLocalization.mk'_spec (Localization.Away b) x s
      have h' := congrArg (awayLift I σ b hb1) h
      rw [map_mul, RingHom.mem_ker.mp hz, zero_mul, IsLocalization.Away.lift_eq] at h'
      exact h'.symm
    rw [← Ideal.map_map, IsLocalization.mk'_mem_map_algebraMap_iff]
    exact ⟨b, Submonoid.mem_powers b, mul_comm b x ▸ hb x hx⟩
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change awayLift I σ b hb1 (algebraMap B _ (φ a)) = 0
    rw [IsLocalization.Away.lift_eq, ← RingHom.comp_apply, hσ, Ideal.Quotient.eq_zero_iff_mem]
    exact ha

theorem quotientMap_bijective_of_ker_eq (φ : A →+* B) (σ : B →+* A ⧸ I)
    (hσ : σ.comp φ = Ideal.Quotient.mk I) (hker : RingHom.ker σ = I.map φ) :
    Function.Bijective (Ideal.quotientMap (I.map φ) φ Ideal.le_comap_map) := by
  let q : B ⧸ I.map φ →+* A ⧸ I := Ideal.Quotient.lift _ σ (fun x hx ↦ by
    rw [← RingHom.mem_ker, hker]; exact hx)
  have h : q.comp (Ideal.quotientMap (I.map φ) φ Ideal.le_comap_map) = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_)
    change σ (φ a) = Ideal.Quotient.mk I a
    rw [← RingHom.comp_apply, hσ]
  refine ⟨Function.LeftInverse.injective (g := q) fun x ↦ RingHom.congr_fun h x, fun z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨q (Ideal.Quotient.mk _ y), ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (q (Ideal.Quotient.mk _ y))
  rw [← ha]
  change Ideal.Quotient.mk _ (φ a) = _
  rw [Ideal.Quotient.eq, ← hker, RingHom.mem_ker, map_sub]
  change σ (φ a) - q (Ideal.Quotient.mk _ y) = 0
  rw [← RingHom.comp_apply, hσ, ha, sub_self]

end Algebraic

section Category

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- Étale `A`-algebras equipped with an `A`-algebra map to `A/I`. -/
abbrev PairArrow : Type (u + 1) :=
  CostructuredArrow (etaleAlgebraInclusion A) (CommAlgCat.of A (A ⧸ I))

/-- The forgetful diagram from `PairArrow I` to `A`-algebras. -/
abbrev pairArrowDiagram : PairArrow I ⥤ CommAlgCat.{u} A :=
  CostructuredArrow.proj (etaleAlgebraInclusion A) (CommAlgCat.of A (A ⧸ I)) ⋙
    etaleAlgebraInclusion A

/-- `PairArrow I` is filtered. Registered as an instance. -/
instance instIsFilteredPairArrow : IsFiltered (PairArrow I) :=
  IsFiltered.of_equivalence (largeIndexEquiv (A := A) (A ⧸ I))

/-- `PairArrow I` is essentially small. Registered as an instance. -/
instance instEssentiallySmallPairArrow : EssentiallySmall.{u} (PairArrow I) :=
  (essentiallySmall_congr (largeIndexEquiv (A := A) (A ⧸ I))).mp inferInstance

/-- The diagram over `PairArrow I` has a colimit. Registered as an instance. -/
instance instHasColimitPairArrowCommAlgCatPairArrowDiagram : HasColimit (pairArrowDiagram I) :=
  have : HasColimitsOfShape (PairArrow I) (CommAlgCat.{u} A) :=
    hasColimitsOfShape_of_essentiallySmall _ _
  inferInstance

variable {I}

/-- The structure ring map `A → B` of an object of `PairArrow I`. -/
abbrev PairArrow.φ (X : PairArrow I) : A →+* X.left.right := X.left.hom.hom

/-- The map `B → A/I` of an object of `PairArrow I`. -/
abbrev PairArrow.σ (X : PairArrow I) : X.left.right →+* A ⧸ I := X.hom.hom.toRingHom

lemma PairArrow.etale (X : PairArrow I) : X.φ.Etale := X.left.prop

lemma PairArrow.σ_comp_φ (X : PairArrow I) : X.σ.comp X.φ = Ideal.Quotient.mk I :=
  RingHom.ext fun a ↦ X.hom.hom.commutes a

variable (I) in

/-- Objects of `PairArrow I` for which `A/I → B/IB` is bijective. -/
def stacksProp : ObjectProperty (PairArrow I) := fun X ↦
  Function.Bijective (Ideal.quotientMap (I.map X.φ) X.φ Ideal.le_comap_map)

/-- An `A`-algebra map to `A/I` built from a ring map compatible with `A`. -/
noncomputable def homToQuotient (Z : CommAlgCat.{u} A) (f : (Z : Type u) →+* A ⧸ I)
    (h : ∀ a, f (algebraMap A Z a) = Ideal.Quotient.mk I a) : Z ⟶ CommAlgCat.of A (A ⧸ I) :=
  CommAlgCat.ofHom { toRingHom := f, commutes' := h }

lemma etale_algebraMap_away (B : CommRingCat.{u}) (b : B) :
    (algebraMap B (Localization.Away b)).Etale :=
  RingHom.etale_algebraMap.mpr inferInstance

/-- The localization `B[1/b]` of an object of `PairArrow I` with `σ b = 1`. -/
noncomputable def PairArrow.away (X : PairArrow I) (b : X.left.right) (hb : X.σ b = 1) :
    PairArrow I :=
  let Yl : (RingHom.toMorphismProperty RingHom.Etale).Under ⊤ (CommRingCat.of A) :=
    MorphismProperty.Under.mk ⊤
      (X.left.hom ≫ CommRingCat.ofHom (algebraMap X.left.right (Localization.Away b)))
      (RingHom.Etale.stableUnderComposition _ _ X.etale (etale_algebraMap_away _ b))
  CostructuredArrow.mk (Y := Yl) (homToQuotient ((etaleAlgebraInclusion A).obj Yl)
    (awayLift I X.σ b hb) (fun a ↦ by
      change awayLift I X.σ b hb (algebraMap _ _ (X.φ a)) = _
      rw [awayLift_algebraMap]
      exact RingHom.congr_fun X.σ_comp_φ a))

/-- The localization morphism to `B[1/b]` in `PairArrow I`. -/
noncomputable def PairArrow.toAway (X : PairArrow I) (b : X.left.right) (hb : X.σ b = 1) :
    X ⟶ X.away b hb :=
  CostructuredArrow.homMk
    (MorphismProperty.Under.homMk (CommRingCat.ofHom
      (algebraMap X.left.right (Localization.Away b))) rfl)
    (by
      ext x
      exact awayLift_algebraMap I X.σ b hb x)

lemma PairArrow.away_stacksProp (X : PairArrow I) (b : X.left.right) (hb1 : X.σ b = 1)
    (hb : ∀ x, X.σ x = 0 → x * b ∈ I.map X.φ) : stacksProp I (X.away b hb1) :=
  quotientMap_bijective_of_ker_eq I _ _ (X.away b hb1).σ_comp_φ
    (ker_awayLift I X.φ X.σ X.σ_comp_φ b hb1 hb)

variable (I)

theorem exists_hom_stacksProp (X : PairArrow I) :
    ∃ Y : (stacksProp I).FullSubcategory, Nonempty (X ⟶ (stacksProp I).ι.obj Y) := by
  obtain ⟨b, hb1, hb⟩ := exists_away_ker_eq I X.φ X.etale X.σ X.σ_comp_φ
  exact ⟨⟨X.away b hb1, X.away_stacksProp b hb1 hb⟩, ⟨X.toAway b hb1⟩⟩

/-- The full subcategory of `PairArrow I` given by `stacksProp I`. -/
abbrev StacksNbhd : Type (u + 1) := (stacksProp I).FullSubcategory

/-- The inclusion of `StacksNbhd I` into `PairArrow I`. -/
abbrev stacksNbhdι : StacksNbhd I ⥤ PairArrow I := (stacksProp I).ι

/-- The inclusion of `StacksNbhd I` is final. Registered as an instance. -/
instance final_stacksNbhdι : (stacksNbhdι I).Final :=
  Functor.final_of_exists_of_isFiltered_of_fullyFaithful _ (exists_hom_stacksProp I)

/-- `StacksNbhd I` is filtered. Registered as an instance. -/
instance instIsFilteredStacksNbhd : IsFiltered (StacksNbhd I) :=
  IsFiltered.of_exists_of_isFiltered_of_fullyFaithful (stacksNbhdι I) (exists_hom_stacksProp I)

end Category

end WeilConjectures.Etale.Henselization


