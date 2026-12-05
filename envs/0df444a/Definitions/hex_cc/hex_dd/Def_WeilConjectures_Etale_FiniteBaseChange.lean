-- Prove2me | Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
-- name    : WeilConjectures_Etale_FiniteBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:56:39.533212+00:00
-- url     : https://prove2.me/theorems/ccdda7dd-0166-58a4-b6fb-ccdc00942811
-- title:
--   The base change morphism for pushforward of étale sheaves along a cartesian square
-- statement:
--   Consider a cartesian square of schemes (universe $u$) $Y'=Y\times_XX'$ with $f:Y\to X$, $g:X'\to X$, $f':Y'\to X'$, $g':Y'\to Y$.
--   - `bcTauLeft`, `bcTau`: the canonical comparison between the two ways of base-changing an étale $X$-scheme to $Y'$ (along $g$ then $f'$, or along $f$ then $g'$).
--   - `bcTheta`: the induced natural transformation $f_*g'_*\to g_*f'_*$ on abelian étale sheaves, given on sections by restriction along `bcTau`.
--   - `bcMap`: its mate, the base change morphism $g^{*}f_*\to f'_*g'^{*}$.
--   - For a geometric point $s':\operatorname{Spec}\Omega\to X'$: `fibPtEquiv` is the bijection between the points of the fibre of $f'$ over $s'$ and those of the fibre of $f$ over $g\circ s'$.
--   - `algPt T t`: the geometric point $\operatorname{Spec}\overline{\kappa(t)}\to T$ at a point $t$ (algebraic closure of the residue field), lying over $t$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959): finite pushforward commutes with arbitrary base change, p. 84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_97.hex_8b.Def_WeilConjectures_Etale_StalkPullbackUnit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The base change morphism for pushforward of étale sheaves along a cartesian square -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

/-- Comparison of the two iterated pullbacks of an étale scheme to `Y'`. -/
def bcTauLeft {V : Scheme.{u}} (v : V ⟶ X) :
    pullback (pullback.snd v g) f' ⟶ pullback (pullback.snd v f) g' :=
  pullback.lift
    (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ g') (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
        Category.assoc, Category.assoc, h.w]))
    (pullback.snd _ _) (pullback.lift_snd _ _ _)

@[reassoc (attr := simp)]
lemma bcTauLeft_snd {V : Scheme.{u}} (v : V ⟶ X) :
    bcTauLeft h v ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
lemma bcTauLeft_fst_fst {V : Scheme.{u}} (v : V ⟶ X) :
    bcTauLeft h v ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.fst _ _ := by
  simp only [bcTauLeft, pullback.lift_fst, pullback.lift_fst_assoc]

@[reassoc (attr := simp)]
lemma bcTauLeft_fst_snd {V : Scheme.{u}} (v : V ⟶ X) :
    bcTauLeft h v ≫ pullback.fst _ _ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g' := by
  simp only [bcTauLeft, pullback.lift_snd, pullback.lift_fst_assoc]

lemma bcTauLeft_naturality {V W : Scheme.{u}} (v : V ⟶ X) (w : W ⟶ X) (φ : V ⟶ W)
    (hφ : φ ≫ w = v) :
    pullback.lift (pullback.fst (pullback.snd v g) f' ≫
        pullback.lift (pullback.fst v g ≫ φ) (pullback.snd v g)
          (by rw [Category.assoc, hφ, pullback.condition]))
      (pullback.snd _ _) (by rw [Category.assoc, pullback.lift_snd, pullback.condition]) ≫
      bcTauLeft h w =
    bcTauLeft h v ≫ pullback.lift (pullback.fst (pullback.snd v f) g' ≫
        pullback.lift (pullback.fst v f ≫ φ) (pullback.snd v f)
          (by rw [Category.assoc, hφ, pullback.condition]))
      (pullback.snd _ _) (by rw [Category.assoc, pullback.lift_snd, pullback.condition]) := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        bcTauLeft_fst_fst_assoc, bcTauLeft_fst_fst]
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_snd_assoc, bcTauLeft_fst_snd]
  · simp only [Category.assoc, pullback.lift_snd,
      bcTauLeft_snd]

/-- The natural comparison between the two base changes of étale `X`-schemes to `Y'`. -/
def bcTau : smallEtaleBaseChange g ⋙ smallEtaleBaseChange f' ⟶
    smallEtaleBaseChange f ⋙ smallEtaleBaseChange g' where
  app V := MorphismProperty.Over.homMk (bcTauLeft h V.hom) (bcTauLeft_snd h V.hom) trivial
  naturality V W φ := by
    apply MorphismProperty.Over.Hom.ext
    exact bcTauLeft_naturality h V.hom W.hom φ.left (MorphismProperty.Over.w φ)

/-- The natural transformation `f_* g'_* ⟶ g_* f'_*` induced by `bcTau`. -/
def bcTheta : smallEtalePushforward g' ⋙ smallEtalePushforward f ⟶
    smallEtalePushforward f' ⋙ smallEtalePushforward g :=
  letI := Functor.isContinuous_comp (smallEtaleBaseChange f) (smallEtaleBaseChange g')
    (smallEtaleSiteTopology X) (smallEtaleSiteTopology Y) (smallEtaleSiteTopology Y')
  letI := Functor.isContinuous_comp (smallEtaleBaseChange g) (smallEtaleBaseChange f')
    (smallEtaleSiteTopology X) (smallEtaleSiteTopology X') (smallEtaleSiteTopology Y')
  Functor.sheafPushforwardContinuousNatTrans (bcTau h) Ab.{u + 1} (smallEtaleSiteTopology X)
    (smallEtaleSiteTopology Y')

lemma bcTheta_app (H : SmallEtaleAbelianSheaf Y') (V : X.Etale) :
    ((bcTheta h).app H).hom.app (op V) = H.obj.map ((bcTau h).app V).op := rfl

/-- The base change morphism `g^* f_* ⟶ f'_* g'^*`. -/
def bcMap : smallEtalePushforward f ⋙ smallEtalePullback g ⟶
    smallEtalePullback g' ⋙ smallEtalePushforward f' :=
  (mateEquiv (smallEtalePullbackPushforwardAdjunction g')
    (smallEtalePullbackPushforwardAdjunction g)).symm (bcTheta h)

lemma bcMap_transpose (G : SmallEtaleAbelianSheaf Y) :
    (smallEtalePushforward f).map ((smallEtalePullbackPushforwardAdjunction g').unit.app G) ≫
        (bcTheta h).app _ =
      (smallEtalePullbackPushforwardAdjunction g).unit.app _ ≫
        (smallEtalePushforward g).map ((bcMap h).app G) :=
  unit_mateEquiv_symm _ _ (bcTheta h) G

lemma bcMap_transpose_apply (G : SmallEtaleAbelianSheaf Y) (V : X.Etale)
    (σ : ToType (G.obj.obj (op ((smallEtaleBaseChange f).obj V)))) :
    ((smallEtalePullback g').obj G).obj.map ((bcTau h).app V).op
        (((smallEtalePullbackPushforwardAdjunction g').unit.app G).hom.app
          (op ((smallEtaleBaseChange f).obj V)) σ) =
      ((bcMap h).app G).hom.app (op ((smallEtaleBaseChange g).obj V))
        (((smallEtalePullbackPushforwardAdjunction g).unit.app
          ((smallEtalePushforward f).obj G)).hom.app (op V) σ) := by
  have h2 := congrArg (fun φ ↦ φ.hom.app (op V)) (bcMap_transpose h G)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at h2
  have h3 := ConcreteCategory.congr_hom h2 σ
  simp only [ConcreteCategory.comp_apply] at h3
  exact h3

lemma bcTauLeft_lift {V T : Scheme.{u}} (v : V ⟶ X) (a : T ⟶ V) (b : T ⟶ Y') (c : T ⟶ X')
    (hc : b ≫ f' = c) (hac : a ≫ v = c ≫ g) :
    (pullback.lift (pullback.lift a c hac : T ⟶ pullback v g) b
        (by rw [pullback.lift_snd, hc]) : T ⟶ pullback (pullback.snd v g) f') ≫ bcTauLeft h v =
      pullback.lift (pullback.lift a (b ≫ g') (by
        rw [hac, ← hc, Category.assoc, Category.assoc, h.w]) : T ⟶ pullback v f) b
        (pullback.lift_snd _ _ _) := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        bcTauLeft_fst_fst]
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_snd_assoc, bcTauLeft_fst_snd]
  · simp only [Category.assoc, pullback.lift_snd,
      bcTauLeft_snd]

section Stalk

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s' : Spec (.of Ω) ⟶ X')

/-- The bijection between the fibre of `f'` over `s'` and the fibre of `f` over `s' ≫ g`. -/
def fibPtEquiv : FibPt f' s' ≃ FibPt f (s' ≫ g) where
  toFun t := ⟨t.1 ≫ g', by rw [Category.assoc, h.w, ← Category.assoc, t.2]⟩
  invFun t := ⟨h.lift t.1 s' t.2, h.lift_snd _ _ _⟩
  left_inv t := Subtype.ext (h.hom_ext (h.lift_fst _ _ _) (by rw [h.lift_snd, t.2]))
  right_inv t := Subtype.ext (h.lift_fst _ _ _)

lemma bc_point (V : X.Etale) (x : (Scheme.pointSmallEtale (s' ≫ g)).fiber.obj V)
    (t' : FibPt f' s') :
    fiberCompEquiv g' t'.1 ((smallEtaleBaseChange f).obj V)
        (liftPt f (s' ≫ g) (fibPtEquiv h s' t') x) =
      (Scheme.pointSmallEtale t'.1).fiber.map ((bcTau h).app V)
        (liftPt f' s' t' (fiberCompEquiv g s' V x)) := by
  apply Over.OverMorphism.ext
  change (pullback.lift (pullback.lift x.left (t'.1 ≫ g') _ : _ ⟶ pullback V.hom f) t'.1 _ :
      _ ⟶ pullback (pullback.snd V.hom f) g') =
    (pullback.lift (pullback.lift x.left s' _ : _ ⟶ pullback V.hom g) t'.1 _ :
      _ ⟶ pullback (pullback.snd V.hom g) f') ≫ bcTauLeft h V.hom
  rw [bcTauLeft_lift h V.hom x.left t'.1 s' t'.2]

variable [IsFinite f]

omit [IsAlgClosed Ω] in
lemma bijective_comp_equiv {α β : Type*} (e : α ≃ β) (P : β → Type*) :
    Function.Bijective (fun (w : ∀ b, P b) (a : α) ↦ w (e a)) := by
  refine ⟨fun w₁ w₂ hw ↦ funext fun b ↦ ?_, fun v ↦ ⟨(Equiv.piCongrLeft P e) v, ?_⟩⟩
  · have := congrFun hw (e.symm b)
    simp only at this
    rwa [Equiv.apply_symm_apply] at this
  · funext a
    exact Equiv.piCongrLeft_apply_apply P e v a

omit [IsAlgClosed Ω] in
lemma bijective_pi_map {α : Type*} {P Q : α → Type*} (φ : ∀ a, P a → Q a)
    (hφ : ∀ a, Function.Bijective (φ a)) :
    Function.Bijective (fun (w : ∀ a, P a) a ↦ φ a (w a)) :=
  ⟨fun _ _ hw ↦ funext fun a ↦ (hφ a).1 (congrFun hw a),
    fun v ↦ ⟨fun a ↦ ((hφ a).2 (v a)).choose, funext fun a ↦ ((hφ a).2 (v a)).choose_spec⟩⟩

end Stalk

/-- The geometric point at `t` given by an algebraic closure of the residue field. -/
def algPt (T : Scheme.{u}) (t : T) : Spec (.of (AlgebraicClosure (T.residueField t))) ⟶ T :=
  (Scheme.SpecToEquivOfField (AlgebraicClosure (T.residueField t)) _).2
    ⟨t, CommRingCat.ofHom (algebraMap (T.residueField t) _)⟩

lemma algPt_default (T : Scheme.{u}) (t : T) : algPt T t default = t := by
  simp [algPt, Scheme.SpecToEquivOfField]

end WeilConjectures.Etale


