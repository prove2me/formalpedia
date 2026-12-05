-- Prove2me | Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst
-- name    : WeilConjectures_HigherDirectImage_SpConst
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:09.298826+00:00
-- url     : https://prove2.me/theorems/969385c4-f0d4-5e0a-9b6f-a8b59ee95340
-- title:
--   Trivialization where germs are bijective
-- statement:
--   For an object $W$ of $S_{\text{ét}}$, an abelian group $M$ and $\sigma:M\to F(W)$, the file constructs $\psi:\underline M_W\to G=F|_W$ (`psi`, adjoint to $\tau$: $m\mapsto(\sigma m)$ restricted along the diagonal section `diagSec`), computes its stalks through `constGerm` ($M\cong(\underline M_W)_p$) and proves: if the germ maps of $\sigma$ are bijective at every point of $W$, then $\psi$ is an isomorphism and $F|_W$ is finite locally constant.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 75.5 (tag 0GJ7), p. 133. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_d8.hex_9e.Def_WeilConjectures_Etale_ConstructibleTorsionBasic
import Definitions.hex_97.hex_8b.Def_WeilConjectures_Etale_StalkPullbackUnit
import Definitions.hex_27.hex_d7.Def_WeilConjectures_HigherDirectImage_SpSection

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Trivialization where germs are bijective -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section Const

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X)
  (M : Ab.{u + 1})

/-- The point of the terminal object over a geometric point. -/
abbrev tP : (Scheme.pointSmallEtale p).fiber.obj (termObj X) :=
  Over.homMk p (Category.comp_id p)

/-- The fibre of the terminal object is a subsingleton. Registered as an instance. -/
instance instSubsingletonObjEtaleFiberPointSmallEtaleTermObj : Subsingleton ((Scheme.pointSmallEtale p).fiber.obj (termObj X)) :=
  ⟨fun a b ↦ by
    have := (Scheme.pointSmallEtale p).uniqueFiberObj (termObj X) (termIsTerminal X)
    exact Subsingleton.elim a b⟩

lemma bijective_constPresheafGerm :
    Function.Bijective ((Scheme.pointSmallEtale p).toPresheafFiber (termObj X) (tP p)
      ((Functor.const (X.Etale)ᵒᵖ).obj M)) := by
  let Φ := Scheme.pointSmallEtale p
  let P := (Functor.const (X.Etale)ᵒᵖ).obj M
  let d : Φ.presheafFiber.obj P ⟶ M :=
    Φ.presheafFiberDesc (P := P) (fun _ _ ↦ 𝟙 M) (fun _ _ _ _ ↦ rfl)
  have hd (V : X.Etale) (x : Φ.fiber.obj V) : Φ.toPresheafFiber V x P ≫ d = 𝟙 M :=
    Φ.toPresheafFiber_presheafFiberDesc (P := P) _ _ V x
  refine ⟨fun a b h ↦ ?_, fun z ↦ ?_⟩
  · have ha := ConcreteCategory.congr_hom (hd (termObj X) (tP p)) a
    have hb := ConcreteCategory.congr_hom (hd (termObj X) (tP p)) b
    simp only [ConcreteCategory.comp_apply] at ha hb
    rw [h] at ha
    exact ha.symm.trans hb
  · obtain ⟨V, x, m, rfl⟩ := Φ.toPresheafFiber_jointly_surjective (P := P) z
    refine ⟨m, ?_⟩
    have h := ConcreteCategory.congr_hom
      (Φ.toPresheafFiber_w ((termIsTerminal X).from V) x P) m
    simp only [ConcreteCategory.comp_apply] at h
    rw [Subsingleton.elim (Φ.fiber.map ((termIsTerminal X).from V) x) (tP p)] at h
    exact h.symm.trans rfl

/-- The adjunction between the constant sheaf and global sections. -/
abbrev cAdjX (X : Scheme.{u}) :=
  constantSheafAdj (smallEtaleSiteTopology X) Ab.{u + 1} (termIsTerminal X)

/-- The identification of `M` with the stalks of the constant sheaf. -/
abbrev constGerm : M ⟶ (Scheme.pointSmallEtale p).sheafFiber.obj
    ((constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj M) :=
  (cAdjX X).unit.app M ≫ (Scheme.pointSmallEtale p).toPresheafFiber (termObj X) (tP p) _

lemma bijective_constGerm : Function.Bijective (constGerm p M) := by
  let Φ := Scheme.pointSmallEtale p
  let P := (Functor.const (X.Etale)ᵒᵖ).obj M
  have hiso : IsIso (Φ.presheafFiber.map (toSheafify (smallEtaleSiteTopology X) P)) :=
    Iso.isIso_inv ((Φ.presheafToSheafCompSheafFiberIso Ab.{u + 1}).app P)
  have hu : (cAdjX X).unit.app M =
      (constantPresheafAdj Ab.{u + 1} (termIsTerminal X)).unit.app M ≫
        (toSheafify (smallEtaleSiteTopology X) P).app (op (termObj X)) :=
    Adjunction.comp_unit_app _ _ M
  let u0 := (constantPresheafAdj Ab.{u + 1} (termIsTerminal X)).unit.app M
  have hc : ∀ m, constGerm p M m = Φ.presheafFiber.map (toSheafify (smallEtaleSiteTopology X) P)
      (Φ.toPresheafFiber (termObj X) (tP p) P (u0 m)) := by
    intro m
    have e1 := ConcreteCategory.congr_hom hu m
    have e2 := ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality
      (toSheafify (smallEtaleSiteTopology X) P) (termObj X) (tP p)) (u0 m)
    rw [constGerm, ConcreteCategory.comp_apply, e1]
    exact e2.symm
  have h0 : Function.Bijective u0 :=
    (ConcreteCategory.isIso_iff_bijective _).1
      (inferInstanceAs (IsIso ((Functor.constCompEvaluationObj Ab.{u + 1}
        (op (termObj X))).hom.app M)))
  have hfun : (constGerm p M : ToType M → _) =
      Φ.presheafFiber.map (toSheafify (smallEtaleSiteTopology X) P) ∘
        Φ.toPresheafFiber (termObj X) (tP p) P ∘ u0 := funext hc
  rw [hfun]
  exact ((ConcreteCategory.isIso_iff_bijective _).1 hiso).comp
    ((bijective_constPresheafGerm p M).comp h0)

end Const

section Psi

variable {S : Scheme.{u}} (F : SmallEtaleAbelianSheaf S) (W : S.Etale) (M : Ab.{u + 1})
  (σ : M ⟶ F.obj.obj (op W))

/-- The structure morphism of an object of the small étale site is étale. Registered as an instance. -/
instance instEtaleHomSchemeDiscretePUnit : Etale W.hom := W.prop

/-- The restriction `F|_W`. -/
abbrev Gp : SmallEtaleAbelianSheaf W.left := (smallEtalePullback W.hom).obj F

/-- The diagonal section `W → W ×_S W`. -/
def diagSec : termObj W.left ⟶ (smallEtaleBaseChange W.hom).obj W :=
  MorphismProperty.Over.homMk (pullback.lift (𝟙 W.left) (𝟙 W.left) rfl)
    (by exact (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm) trivial

/-- The map `M → Γ(W, F|_W)` through the diagonal. -/
def tau : M ⟶ (Gp F W).obj.obj (op (termObj W.left)) :=
  σ ≫ ((smallEtalePullbackPushforwardAdjunction W.hom).unit.app F).hom.app (op W) ≫
    (Gp F W).obj.map (diagSec W).op

/-- The map `M_W → F|_W` adjoint to `tau`. -/
def psi : (constantSheaf (smallEtaleSiteTopology W.left) Ab.{u + 1}).obj M ⟶ Gp F W :=
  ((cAdjX W.left).homEquiv M (Gp F W)).symm (tau F W M σ)

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ W.left)

lemma sheafFiber_psi_constGerm (m : ToType M) :
    (Scheme.pointSmallEtale p).sheafFiber.map (psi F W M σ) (constGerm p M m) =
      (sheafFiberPullbackIso W.hom p).hom.app F (germMap F W (fun m ↦ σ m) (ptW W p) m) := by
  let Φ := Scheme.pointSmallEtale p

  have h1 : Φ.sheafFiber.map (psi F W M σ) (constGerm p M m) =
      Φ.toPresheafFiber (termObj W.left) (tP p) (Gp F W).obj (tau F W M σ m) := by
    have hτ : ((cAdjX W.left).unit.app M ≫ (psi F W M σ).hom.app (op (termObj W.left))) =
        tau F W M σ := by
      have := Adjunction.homEquiv_unit (cAdjX W.left) M (Gp F W) (psi F W M σ)
      rw [psi, Equiv.apply_symm_apply] at this
      exact this.symm
    rw [← hτ]
    change (Φ.toPresheafFiber (termObj W.left) (tP p) _ ≫
      Φ.presheafFiber.map (psi F W M σ).hom) ((cAdjX W.left).unit.app M m) = _
    rw [Φ.toPresheafFiber_naturality]
    rfl

  have hfib : Φ.fiber.map (diagSec W) (tP p) = fiberCompEquiv W.hom p W (ptW W p) := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (p ≫ pullback.lift (𝟙 W.left) (𝟙 W.left) rfl) ≫ pullback.fst W.hom W.hom =
        pullback.lift p p _ ≫ pullback.fst W.hom W.hom
      rw [Category.assoc, pullback.lift_fst, Category.comp_id, pullback.lift_fst]
    · change (p ≫ pullback.lift (𝟙 W.left) (𝟙 W.left) rfl) ≫ pullback.snd W.hom W.hom =
        pullback.lift p p _ ≫ pullback.snd W.hom W.hom
      rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd]
  have h2 := ConcreteCategory.congr_hom
    (Φ.toPresheafFiber_w (diagSec W) (tP p) (Gp F W).obj)
    (((smallEtalePullbackPushforwardAdjunction W.hom).unit.app F).hom.app (op W) (σ m))
  have h3 := ConcreteCategory.congr_hom
    (toPresheafFiber_sheafFiberPullbackIso_hom W.hom p F W (ptW W p)) (σ m)
  rw [hfib] at h2
  rw [h1]
  exact h2.trans h3.symm

theorem isIso_psi (hb : ∀ w : W.left, BijAt F W (fun m : ToType M ↦ σ m) w) :
    IsIso (psi F W M σ) := by
  have hP := isConservative_pointSmallEtale_ulift (fun w : W.left ↦ geomPt W.left w) (by
    ext w
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨w, default, geomPt_default W.left w⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun w : W.left ↦
      Point.ulift.{u, u + 1}
        (Scheme.pointSmallEtale (geomPt W.left w)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{u + 1}).map (psi F W M σ)) := by
    rintro ⟨_, ⟨w⟩⟩
    change IsIso ((Point.ulift.{u, u + 1}
      (Scheme.pointSmallEtale (geomPt W.left w))).sheafFiber.map (psi F W M σ))
    rw [isIso_map_iff_of_iso (sheafFiberUliftIso _), ConcreteCategory.isIso_iff_bijective]
    have hcomp : (Scheme.pointSmallEtale (geomPt W.left w)).sheafFiber.map (psi F W M σ) ∘
        constGerm (geomPt W.left w) M =
        (sheafFiberPullbackIso W.hom (geomPt W.left w)).hom.app F ∘
          germMap F W (fun m : ToType M ↦ σ m) (ptW W (geomPt W.left w)) :=
      funext (sheafFiber_psi_constGerm F W M σ (geomPt W.left w))
    have hiso : Function.Bijective
        ((sheafFiberPullbackIso W.hom (geomPt W.left w)).hom.app F) :=
      (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
    have hR : Function.Bijective
        ((Scheme.pointSmallEtale (geomPt W.left w)).sheafFiber.map (psi F W M σ) ∘
          constGerm (geomPt W.left w) M) :=
      hcomp ▸ hiso.comp (hb w)
    exact (Function.Bijective.of_comp_iff _ (bijective_constGerm _ M)).1 hR
  exact (hP.jointlyReflectIsomorphisms Ab.{u + 1}).isIso _

theorem isFiniteLocallyConstant_pullback_of_bijAt [Finite (ToType M)]
    (hb : ∀ w : W.left, BijAt F W (fun m : ToType M ↦ σ m) w) :
    IsFiniteLocallyConstant ((smallEtalePullback W.hom).obj F) := by
  have := isIso_psi F W M σ hb
  exact (isFiniteLocallyConstant_iso (asIso (psi F W M σ))).1
    (isFiniteLocallyConstant_constant W.left M)

end Psi

end WeilConjectures.HigherDirectImage.Sp


