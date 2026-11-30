-- Prove2me | Definitions.hex_cc.hex_82.Def_AlgebraicGeometry_EtaleMayerVietorisBoundaryBaseChange
-- name    : AlgebraicGeometry_EtaleMayerVietorisBoundaryBaseChange
-- status  : Definition
-- author  : @tomasz
-- created : 2026-11-28T10:22:28.249048+00:00
-- url     : https://prove2.me/theorems/cc829b4e-f4ea-4c9a-96c1-0bd2cfc3c9ce
-- title:
--   Mayer–Vietoris boundaries under change of small étale site
-- statement:
--   The overlap boundary for a two-open cover commutes with canonical cohomological restriction and with a map of coefficient sheaves.
-- source:
--   Stacks Project, Lemma 59.63.6, https://stacks.math.columbia.edu/tag/0A3P.

import Definitions.hex_ed.hex_eb.Def_AlgebraicGeometry_EtaleArtinSchreierNaturality
import Definitions.hex_32.hex_42.Def_AlgebraicGeometry_EtaleOverlapBoundary

noncomputable section

section

section

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits Opposite
namespace PhilipponSheafCohomology
universe u v
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}]
private abbrev constantIntegers : Sheaf J AddCommGrpCat.{v} :=
  (constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift.{v} ℤ))
private def constantSections {T : C} (hT : IsTerminal T) (F : Sheaf J AddCommGrpCat.{v}) :
    (constantIntegers J ⟶ F) ≃ F.obj.obj (op T) :=
  ((constantSheafAdj J AddCommGrpCat.{v} hT).homEquiv _ _).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _).toEquiv

private theorem constantSections_map {T : C} (hT : IsTerminal T)
    {F G : Sheaf J AddCommGrpCat.{v}} (f : F ⟶ G) (x : constantIntegers J ⟶ F) :
    constantSections J hT G (x ≫ f) = f.hom.app (op T) (constantSections J hT F x) := by
  unfold constantSections
  change AddCommGrpCat.uliftZMultiplesAddEquiv _
    ((constantSheafAdj J AddCommGrpCat.{v} hT).homEquiv _ _ (x ≫ f)) = _
  rw [Adjunction.homEquiv_naturality_right]
  rfl

/-- The terminal free-sheaf isomorphism sends the free generator to `1`. -/
theorem representedSections_freeTerminalIso_hom_comp {T : C} (hT : IsTerminal T)
    (F : Sheaf J AddCommGrpCat.{v}) (t : constantIntegers J ⟶ F) :
    representedSections J F T ((freeTerminalIso J hT).hom ≫ t) =
      (constantSheafAdj J AddCommGrpCat.{v} hT).homEquiv _ F t (ULift.up (1 : ℤ)) := by
  rw [representedSections_map]
  change t.hom.app (op T) (representedSections J _ T
    ((representedSections J _ T).symm (constantSections J hT _ (𝟙 _)))) = _
  rw [Equiv.apply_symm_apply, ← constantSections_map J hT, Category.id_comp]
  rfl


end PhilipponSheafCohomology

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open PhilipponExtComparison (comparison)
namespace PhilipponExtComparisonComposition
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasExt C] [HasExt D]
/-- Comparison and a coefficient map commute with the degree-zero
connecting map in the first variable of Ext. -/
theorem comparison_contravariant_boundary (L : C ⥤ D)
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    {S : ShortComplex C} {T : ShortComplex D} (hS : S.ShortExact) (hT : T.ShortExact)
    (m : T ⟶ S.map L) {F : C} {G : D} (t : S.X₁ ⟶ F) (c : L.obj F ⟶ G) :
    (comparison L m.τ₃ F 1 (hS.extClass.comp (Ext.mk₀ t) (add_zero 1))).comp
      (Ext.mk₀ c) (add_zero 1) =
    hT.extClass.comp (Ext.mk₀ (m.τ₁ ≫ L.map t ≫ c)) (add_zero 1) := by
  let hL := hS.map_of_exact L
  change ((Ext.mk₀ m.τ₃).comp ((hS.extClass.comp (Ext.mk₀ t) (add_zero 1)).mapExactFunctor L)
    (zero_add 1)).comp (Ext.mk₀ c) (add_zero 1) = _
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass]
  have h := hT.extClass_naturality hL m
  rw [← Ext.comp_assoc_of_third_deg_zero, ← h]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]


end PhilipponExtComparisonComposition

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open PhilipponEtaleBaseChangeComparison (baseChange)
open PhilipponEtaleSmallSite (pullbackAdjunction pullbackSheaves)
open PhilipponEtaleClosedPushforward (pushforward)
open PhilipponSheafCohomology (freeOn representedSections representedSections_map representedSections_restrict)


namespace PhilipponEtaleFreeRepresentableBaseChange

universe u

private abbrev Ab (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

variable {X Y : Scheme.{u}} (a : Y ⟶ X)

/-- Maps from the inverse image of a free representable sheaf are sections
on the base-changed chart. -/
def homEquiv (U : X.Etale) (F : Ab Y) :
    ((pullbackSheaves a).obj ((freeOn X.smallEtaleTopology).obj U) ⟶ F) ≃
      F.obj.obj (op ((baseChange a).obj U)) :=
  ((pullbackAdjunction a).homEquiv _ F).trans
    (representedSections X.smallEtaleTopology ((pushforward a).obj F) U)

private theorem homEquiv_comp (U : X.Etale) {F G : Ab Y}
    (f : (pullbackSheaves a).obj ((freeOn X.smallEtaleTopology).obj U) ⟶ F) (g : F ⟶ G) :
    homEquiv a U G (f ≫ g) = g.hom.app (op ((baseChange a).obj U)) (homEquiv a U F f) := by
  simp only [homEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_right]
  exact representedSections_map X.smallEtaleTopology ((pushforward a).map g) U _

private theorem homEquiv_restrict {U V : X.Etale} (f : U ⟶ V) {G : Ab Y}
    (g : (pullbackSheaves a).obj ((freeOn X.smallEtaleTopology).obj V) ⟶ G) :
    homEquiv a U G ((pullbackSheaves a).map ((freeOn X.smallEtaleTopology).map f) ≫ g) =
      G.obj.map ((baseChange a).map f).op (homEquiv a V G g) := by
  simp only [homEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_left]
  exact representedSections_restrict X.smallEtaleTopology f _

/-- Under the section equivalence, the map obtained by pulling back a chart
section and applying a coefficient map is evaluation of its adjunct. -/
theorem homEquiv_map_comp (U : X.Etale) {F : Ab X} {G : Ab Y}
    (t : (freeOn X.smallEtaleTopology).obj U ⟶ F) (c : (pullbackSheaves a).obj F ⟶ G) :
    homEquiv a U G ((pullbackSheaves a).map t ≫ c) =
      (((pullbackAdjunction a).homEquiv F G c).hom.app (op U))
        (representedSections X.smallEtaleTopology F U t) := by
  simp only [homEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_left]
  exact representedSections_map X.smallEtaleTopology ((pullbackAdjunction a).homEquiv F G c) U t

/-- Inverse image takes a free representable sheaf to the free representable
sheaf of the base-changed chart. -/
def pullbackFreeOnIso (U : X.Etale) :
    (pullbackSheaves a).obj ((freeOn X.smallEtaleTopology).obj U) ≅
      (freeOn Y.smallEtaleTopology).obj ((baseChange a).obj U) := by
  let V := (baseChange a).obj U
  let P := (pullbackSheaves a).obj ((freeOn X.smallEtaleTopology).obj U)
  let Q := (freeOn Y.smallEtaleTopology).obj V
  let α := homEquiv a U
  let β (F : Ab Y) := representedSections Y.smallEtaleTopology F V
  let u : P ⟶ Q := (α Q).symm (β Q (𝟙 Q))
  let v : Q ⟶ P := (β P).symm (α P (𝟙 P))
  have hu : α Q u = β Q (𝟙 Q) := Equiv.apply_symm_apply _ _
  have hv : β P v = α P (𝟙 P) := Equiv.apply_symm_apply _ _
  refine ⟨u, v, (α P).injective ?_, (β Q).injective ?_⟩
  · change homEquiv a U P (u ≫ v) = α P (𝟙 P)
    rw [homEquiv_comp, hu, ← hv]
    exact (representedSections_map Y.smallEtaleTopology v V (𝟙 Q)).symm.trans
      (congrArg (β P) (Category.id_comp v))
  · change representedSections Y.smallEtaleTopology Q V (v ≫ u) = β Q (𝟙 Q)
    rw [representedSections_map, hv, ← hu]
    exact (homEquiv_comp a U (𝟙 P) u).symm.trans (congrArg (α Q) (Category.id_comp u))

theorem homEquiv_pullbackFreeOnIso_comp (U : X.Etale) {F : Ab Y}
    (f : (freeOn Y.smallEtaleTopology).obj ((baseChange a).obj U) ⟶ F) :
    homEquiv a U F ((pullbackFreeOnIso a U).hom ≫ f) =
      representedSections Y.smallEtaleTopology F ((baseChange a).obj U) f := by
  rw [homEquiv_comp]
  change f.hom.app _ ((homEquiv a U _)
    ((homEquiv a U _).symm (representedSections Y.smallEtaleTopology _ _ (𝟙 _)))) = _
  rw [Equiv.apply_symm_apply, ← representedSections_map, Category.id_comp]

theorem representedSections_pullbackFreeOnIso_inv_comp (U : X.Etale) {F : Ab Y}
    (f : (pullbackSheaves a).obj ((freeOn X.smallEtaleTopology).obj U) ⟶ F) :
    representedSections Y.smallEtaleTopology F ((baseChange a).obj U)
      ((pullbackFreeOnIso a U).inv ≫ f) = homEquiv a U F f := by
  rw [← homEquiv_pullbackFreeOnIso_comp, Iso.hom_inv_id_assoc]

/-- The free representable comparison commutes with maps of charts. -/
theorem pullbackFreeOnIso_naturality {U V : X.Etale} (f : U ⟶ V) :
    (pullbackSheaves a).map ((freeOn X.smallEtaleTopology).map f) ≫ (pullbackFreeOnIso a V).hom =
      (pullbackFreeOnIso a U).hom ≫ (freeOn Y.smallEtaleTopology).map ((baseChange a).map f) := by
  apply (homEquiv a U _).injective
  rw [homEquiv_restrict, homEquiv_pullbackFreeOnIso_comp,
    ← Category.comp_id (pullbackFreeOnIso a V).hom, homEquiv_pullbackFreeOnIso_comp]
  rw [← Category.comp_id ((freeOn Y.smallEtaleTopology).map ((baseChange a).map f)),
    representedSections_restrict]

end PhilipponEtaleFreeRepresentableBaseChange

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponEtaleAcyclicCohomology (terminalComparison)
open PhilipponEtaleBaseChangeComparison (baseChange)
open PhilipponEtaleFreeRepresentableBaseChange (pullbackFreeOnIso pullbackFreeOnIso_naturality)
open PhilipponEtaleMayerVietoris (mayerVietoris)
open PhilipponEtaleSmallSite (pullbackSheaves pullbackAdjunction)
open PhilipponSheafCohomology (freeOn)


namespace PhilipponEtaleMayerVietorisBaseChange

universe u

private abbrev openChart {X : Scheme.{u}} (U : X.Opens) : X.Etale := Scheme.Etale.mk U.ι

variable {X Y : Scheme.{u}} (a : Y ⟶ X)

/-- Base change of an open chart is represented by the inverse image open. -/
def preimageChartIso (U : X.Opens) : openChart (a ⁻¹ᵁ U) ≅ (baseChange a).obj (openChart U) :=
  MorphismProperty.Over.isoMk (isPullback_morphismRestrict a U).isoPullback
    (isPullback_morphismRestrict a U).isoPullback_hom_snd

private theorem chartHom_ext {A B : Y.Etale} [Mono B.hom] (f g : A ⟶ B) : f = g :=
  MorphismProperty.Over.Hom.ext ((cancel_mono B.hom).mp
    ((MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm))

/-- The comparison from a chart identified with a base change to the inverse
image of the original free representable sheaf. -/
def freeChartComparison {U : X.Etale} {V : Y.Etale} (j : V ⟶ (baseChange a).obj U) :
    (freeOn Y.smallEtaleTopology).obj V ⟶ (pullbackSheaves a).obj ((freeOn X.smallEtaleTopology).obj U) :=
  (freeOn Y.smallEtaleTopology).map j ≫ (pullbackFreeOnIso a U).inv

private theorem freeChartComparison_natural {U V : X.Etale} {U' V' : Y.Etale}
    (f : U ⟶ V) (g : U' ⟶ V') (i : U' ⟶ (baseChange a).obj U) (j : V' ⟶ (baseChange a).obj V)
    (h : g ≫ j = i ≫ (baseChange a).map f) :
    (freeOn Y.smallEtaleTopology).map g ≫ freeChartComparison a j =
      freeChartComparison a i ≫ (pullbackSheaves a).map ((freeOn X.smallEtaleTopology).map f) := by
  apply (cancel_mono (pullbackFreeOnIso a V).hom).mp
  simp only [freeChartComparison, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    pullbackFreeOnIso_naturality, Iso.inv_hom_id_assoc, ← Functor.map_comp]
  exact congrArg (freeOn Y.smallEtaleTopology).map h

/-- Inverse-image opens give a map from their Mayer–Vietoris short complex
to the pulled-back short complex on the original scheme. -/
def shortComplexMap (U V : X.Opens) (h : U ⊔ V = ⊤) :
    let h' : (a ⁻¹ᵁ U) ⊔ (a ⁻¹ᵁ V) = ⊤ := by
      rw [← Scheme.Hom.preimage_sup, h, Scheme.Hom.preimage_top]
    (mayerVietoris (a ⁻¹ᵁ U) (a ⁻¹ᵁ V) h').shortComplex ⟶
      (mayerVietoris U V h).shortComplex.map (pullbackSheaves a) := by
  intro h'
  let S := mayerVietoris U V h
  let T := mayerVietoris (a ⁻¹ᵁ U) (a ⁻¹ᵁ V) h'
  let L := pullbackSheaves a
  let : L.Additive := (pullbackAdjunction a).left_adjoint_additive
  let P := freeOn X.smallEtaleTopology
  let Q := freeOn Y.smallEtaleTopology
  let j₁ : T.X₁ ⟶ (baseChange a).obj S.X₁ := (preimageChartIso a (U ⊓ V)).hom
  let j₂ : T.X₂ ⟶ (baseChange a).obj S.X₂ := (preimageChartIso a U).hom
  let j₃ : T.X₃ ⟶ (baseChange a).obj S.X₃ := (preimageChartIso a V).hom
  let j₄ : T.X₄ ⟶ (baseChange a).obj S.X₄ := (terminalComparison a).inv
  let i₁ := freeChartComparison a j₁
  let i₂ := freeChartComparison a j₂
  let i₃ := freeChartComparison a j₃
  let i₄ := freeChartComparison a j₄
  let : Mono ((baseChange a).obj S.X₂).hom := inferInstanceAs (Mono (pullback.snd U.ι a))
  let : Mono ((baseChange a).obj S.X₃).hom := inferInstanceAs (Mono (pullback.snd V.ι a))
  let : Mono ((baseChange a).obj S.X₄).hom := inferInstanceAs (Mono (pullback.snd (𝟙 X) a))
  have h₁₂ : Q.map T.f₁₂ ≫ i₂ = i₁ ≫ L.map (P.map S.f₁₂) :=
    freeChartComparison_natural a S.f₁₂ T.f₁₂ j₁ j₂ (chartHom_ext _ _)
  have h₁₃ : Q.map T.f₁₃ ≫ i₃ = i₁ ≫ L.map (P.map S.f₁₃) :=
    freeChartComparison_natural a S.f₁₃ T.f₁₃ j₁ j₃ (chartHom_ext _ _)
  have h₂₄ : Q.map T.f₂₄ ≫ i₄ = i₂ ≫ L.map (P.map S.f₂₄) :=
    freeChartComparison_natural a S.f₂₄ T.f₂₄ j₂ j₄ (chartHom_ext _ _)
  have h₃₄ : Q.map T.f₃₄ ≫ i₄ = i₃ ≫ L.map (P.map S.f₃₄) :=
    freeChartComparison_natural a S.f₃₄ T.f₃₄ j₃ j₄ (chartHom_ext _ _)
  let b : Q.obj T.X₂ ⊞ Q.obj T.X₃ ⟶ L.obj (P.obj S.X₂ ⊞ P.obj S.X₃) :=
    biprod.desc (i₂ ≫ L.map biprod.inl) (i₃ ≫ L.map biprod.inr)
  refine { τ₁ := i₁, τ₂ := b, τ₃ := i₄, comm₁₂ := ?_, comm₂₃ := ?_ }
  · change i₁ ≫ L.map (biprod.lift (P.map S.f₁₂) (-P.map S.f₁₃)) =
      biprod.lift (Q.map T.f₁₂) (-Q.map T.f₁₃) ≫ b
    dsimp only [b]
    rw [biprod.lift_desc]
    simp only [biprod.lift_eq, L.map_add, L.map_comp, L.map_neg,
      Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg, ← Category.assoc, h₁₂, h₁₃]
    rfl
  · change b ≫ L.map (biprod.desc (P.map S.f₂₄) (P.map S.f₃₄)) =
      biprod.desc (Q.map T.f₂₄) (Q.map T.f₃₄) ≫ i₄
    apply biprod.hom_ext'
    · simp only [b, Category.assoc, biprod.inl_desc_assoc, ← L.map_comp, biprod.inl_desc, h₂₄]
    · simp only [b, Category.assoc, biprod.inr_desc_assoc, ← L.map_comp, biprod.inr_desc, h₃₄]

end PhilipponEtaleMayerVietorisBaseChange

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open PhilipponEtaleAcyclicCohomology (globalSections globalSectionsIso isTerminal
  pullbackConstantIso terminalComparison)
open PhilipponEtaleFreeRepresentableBaseChange
  (homEquiv_map_comp representedSections_pullbackFreeOnIso_inv_comp)
open PhilipponEtaleMayerVietoris (mayerVietoris overlapBoundary)
open PhilipponEtaleMayerVietorisBaseChange (freeChartComparison preimageChartIso shortComplexMap)
open PhilipponEtalePrimeTorsionComparison (restrict)
open PhilipponEtaleSmallSite (pullbackAdjunction pullbackSheaves)
open PhilipponSheafCohomology (freeOn freeTerminalIso representedSections
  representedSections_freeTerminalIso_hom_comp representedSections_restrict)


namespace PhilipponEtaleOverlapBoundaryBaseChange

universe u

private abbrev Ab (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}
private abbrev Z₀ := AddCommGrpCat.of (ULift.{u} ℤ)
private abbrev C (X : Scheme.{u}) :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj Z₀
private abbrev e (X : Scheme.{u}) := freeTerminalIso X.smallEtaleTopology (isTerminal X)
private abbrev constMap {X Y : Scheme.{u}} (a : Y ⟶ X) :
    C Y ⟶ (pullbackSheaves a).obj (C X) := (pullbackConstantIso a).inv.app Z₀

variable {X Y : Scheme.{u}} (a : Y ⟶ X)

private theorem terminal_hom_comparison :
    freeChartComparison a (terminalComparison a).inv ≫ (pullbackSheaves a).map (e X).hom =
      (e Y).hom ≫ constMap a := by
  let L := pullbackSheaves a
  let adj := pullbackAdjunction a
  let c (Z : Scheme.{u}) := constantSheafAdj Z.smallEtaleTopology AddCommGrpCat.{u} (isTerminal Z)
  let T := Scheme.Etale.mk (𝟙 X)
  let T' := Scheme.Etale.mk (𝟙 Y)
  apply (representedSections Y.smallEtaleTopology (L.obj (C X)) T').injective
  rw [representedSections_freeTerminalIso_hom_comp]
  unfold freeChartComparison
  rw [Category.assoc, representedSections_restrict, representedSections_pullbackFreeOnIso_inv_comp]
  rw [← Category.comp_id (L.map (e X).hom), homEquiv_map_comp]
  change ((globalSectionsIso a).hom.app (L.obj (C X)))
      ((adj.homEquiv (C X) (L.obj (C X)) (𝟙 _)).hom.app (op T)
        (representedSections X.smallEtaleTopology (C X) T ((e X).hom))) =
    (c Y).homEquiv Z₀ (L.obj (C X)) (constMap a) (ULift.up 1)
  have hOne : representedSections X.smallEtaleTopology (C X) T ((e X).hom) =
      (c X).homEquiv Z₀ (C X) (𝟙 _) (ULift.up 1) := by
    rw [← Category.comp_id (e X).hom, representedSections_freeTerminalIso_hom_comp]
    rfl
  have hu : adj.homEquiv (C X) (L.obj (C X)) (𝟙 _) = adj.unit.app (C X) := by
    rw [Adjunction.homEquiv_unit, (PhilipponEtaleClosedPushforward.pushforward a).map_id]
    exact Category.comp_id _
  have hc : (c X).homEquiv Z₀ (C X) (𝟙 _) = (c X).unit.app Z₀ := by
    rw [Adjunction.homEquiv_unit, (globalSections X).map_id]
    exact Category.comp_id _
  let d := ((c X).comp adj).ofNatIsoRight (globalSectionsIso a)
  have hg : (c Y).homEquiv Z₀ (L.obj (C X)) (constMap a) = d.unit.app Z₀ :=
    Adjunction.homEquiv_leftAdjointUniq_hom_app (c Y) d Z₀
  have hd : d.unit.app Z₀ = (c X).unit.app Z₀ ≫
      (globalSections X).map (adj.unit.app (C X)) ≫ (globalSectionsIso a).hom.app (L.obj (C X)) := by
    change (((c X).comp adj).unit.app Z₀) ≫ (globalSectionsIso a).hom.app (L.obj (C X)) = _
    rw [Adjunction.comp_unit_app, Category.assoc]
  rw [hOne, hu, hc, hg, hd]
  rfl

private theorem terminal_inv_comparison :
    (e Y).inv ≫ freeChartComparison a (terminalComparison a).inv =
      constMap a ≫ (pullbackSheaves a).map (e X).inv := by
  apply (cancel_mono ((pullbackSheaves a).map (e X).hom)).mp
  rw [Category.assoc, terminal_hom_comparison, Iso.inv_hom_id_assoc, Category.assoc,
    ← (pullbackSheaves a).map_comp, Iso.inv_hom_id, (pullbackSheaves a).map_id, Category.comp_id]

/-- The overlap boundary commutes with canonical cohomological restriction
and with applying the chosen map of coefficients. -/
theorem overlapBoundary_baseChange (U V : X.Opens) (h : U ⊔ V = ⊤)
    (h' : (a ⁻¹ᵁ U) ⊔ (a ⁻¹ᵁ V) = ⊤) {F : Ab X} {G : Ab Y}
    (t : (mayerVietoris U V h).shortComplex.X₁ ⟶ F) (c : (pullbackSheaves a).obj F ⟶ G) :
    Sheaf.H.map c 1 (restrict a F 1 (overlapBoundary U V h F (Ext.mk₀ t))) =
      overlapBoundary (a ⁻¹ᵁ U) (a ⁻¹ᵁ V) h' G
        (Ext.mk₀ (freeChartComparison a (preimageChartIso a (U ⊓ V)).hom ≫
          (pullbackSheaves a).map t ≫ c)) := by
  let L := pullbackSheaves a
  let S := mayerVietoris U V h
  let T := mayerVietoris (a ⁻¹ᵁ U) (a ⁻¹ᵁ V) h'
  let m : T.shortComplex ⟶ S.shortComplex.map L := shortComplexMap a U V h
  let ex : S.shortComplex.X₃ ≅ C X := e X
  let ey : T.shortComplex.X₃ ≅ C Y := e Y
  let i : T.shortComplex.X₃ ⟶ L.obj S.shortComplex.X₃ := m.τ₃
  let d := S.shortComplex_shortExact.extClass.comp (Ext.mk₀ t) (add_zero 1)
  let d' := T.shortComplex_shortExact.extClass.comp (Ext.mk₀ (m.τ₁ ≫ L.map t ≫ c)) (add_zero 1)
  let : L.Additive := (pullbackAdjunction a).left_adjoint_additive
  let : L.IsLeftAdjoint := (pullbackAdjunction a).isLeftAdjoint
  have ht : ey.inv ≫ i = constMap a ≫ L.map ex.inv := terminal_inv_comparison a
  change ((PhilipponExtComparison.comparison L (constMap a) F 1
      ((Ext.mk₀ ex.inv).comp d (zero_add 1))).comp (Ext.mk₀ c) (add_zero 1)) =
    (Ext.mk₀ ey.inv).comp d' (zero_add 1)
  have hd := PhilipponExtComparisonComposition.comparison_contravariant_boundary L
    S.shortComplex_shortExact T.shortComplex_shortExact m t c
  change (PhilipponExtComparison.comparison L m.τ₃ F 1 d).comp (Ext.mk₀ c) (add_zero 1) = d' at hd
  rw [← hd]
  change ((Ext.mk₀ (constMap a)).comp
        (((Ext.mk₀ ex.inv).comp d (zero_add 1)).mapExactFunctor L) (zero_add 1)).comp
      (Ext.mk₀ c) (add_zero 1) =
    (Ext.mk₀ ey.inv).comp
      (((Ext.mk₀ i).comp (d.mapExactFunctor L) (zero_add 1)).comp
        (Ext.mk₀ c) (add_zero 1)) (zero_add 1)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc,
    ← ht, ← Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc]

end PhilipponEtaleOverlapBoundaryBaseChange

end

end


