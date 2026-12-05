-- Prove2me | Definitions.hex_a8.hex_0e.Def_WeilConjectures_TraceFormula_FinitenessCoverConv
-- name    : WeilConjectures_TraceFormula_FinitenessCoverConv
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:13:01.017896+00:00
-- url     : https://prove2.me/theorems/a80ead02-7c3b-5634-8389-13a8fa626b2c
-- title:
--   Frames and trivializations of locally constant sheaves
-- statement:
--   - `abOf A₀`: a group as an object of `Ab` one universe up; `lcDown` the bijection between locally constant functions with values in $A_0$ and in its lift.
--   - `topIso`, `aV`: an étale object as the image of the terminal object of its own small étale site.
--   - `isoLC_of_isFrame`: a frame gives an isomorphism of $L|_P$ with the constant sheaf.
--   - `frInv`, `frEval`: inverse of a frame and evaluation of one frame in another; two frames over the same $W$ give isomorphic groups (`nonempty_addEquiv_of_frames`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_cc.Def_WeilConjectures_TraceFormula_FinitenessCoverRestr

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Frames and trivializations of locally constant sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X}

/-- A group `A₀` as an object of `Ab` one universe up. -/
abbrev abOf (A₀ : Type u) [AddCommGroup A₀] : Ab.{u + 1} := AddCommGrpCat.of (ULift.{u + 1} A₀)

/-- An étale object `U` is the image of the terminal object of `U`'s small étale site. -/
def topIso (U : X.Etale) : (etaleMap U.hom).obj (topEtale U.left) ≅ U :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ U.hom = 𝟙 _ ≫ U.hom
    rfl)

/-- The map to `P` from an étale object over `P`, viewed over `X`. -/
def aV {P : X.Etale} (V : P.left.Etale) : (etaleMap P.hom).obj V ⟶ P :=
  MorphismProperty.Over.homMk V.hom rfl trivial

/-- Locally constant functions into `ULift M₀` as locally constant functions into `M₀`. -/
def lcDown (V : X.Etale) (M₀ : Type u) [AddCommGroup M₀] :
    LocallyConstant V.left (ULift.{u + 1} M₀) →+ LocallyConstant V.left M₀ where
  toFun c := c.map ULift.down
  map_zero' := rfl
  map_add' _ _ := rfl

lemma bijective_lcDown (V : X.Etale) (M₀ : Type u) [AddCommGroup M₀] :
    Function.Bijective (lcDown V M₀) :=
  ⟨fun c c' h ↦ by
      ext y
      exact DFunLike.congr_fun h y,
    fun c ↦ ⟨c.map ULift.up, by ext y; rfl⟩⟩

lemma aV_comp {P : X.Etale} {V V' : P.left.Etale} (g : V' ⟶ V) :
    (etaleMap P.hom).map g ≫ aV V = aV V' :=
  MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w g)

/-- The isomorphism of `L` restricted to `P` with the constant sheaf, given by a frame. -/
def isoLC_of_isFrame {M₀ : Type u} [AddCommGroup M₀] {P : X.Etale} (f : M₀ →+ Γs L P)
    (hf : IsFrame f) : LC (X := P.left) (abOf M₀) ≅ (restr P.hom).obj L :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun V ↦
    (AddEquiv.ofBijective ((PhiHom f (aV V.unop)).comp (lcDown ((etaleMap P.hom).obj V.unop) M₀))
      ((hf _ (aV V.unop)).comp (bijective_lcDown _ M₀))).toAddCommGrpIso) (by
    intro V V' g
    ext c
    change Phi f (aV V'.unop) ((c.comap g.unop.left.base.hom).map ULift.down) =
      L.obj.map ((etaleMap P.hom).map g.unop).op (Phi f (aV V.unop) (c.map ULift.down))
    rw [← Phi_natural, aV_comp]
    rfl))

lemma IsFrame.comp_addEquiv {M₀ N₀ : Type u} [AddCommGroup M₀] [AddCommGroup N₀] {W : X.Etale}
    {f : M₀ →+ Γs L W} (hf : IsFrame f) (e : N₀ ≃+ M₀) : IsFrame (f.comp e.toAddMonoidHom) := by
  intro V a
  have : Phi (f.comp e.toAddMonoidHom) a = Phi f a ∘ (fun c ↦ c.map e) := by
    funext c
    symm
    refine eq_Phi _ a c _ fun m ↦ ?_
    show L.obj.map (pcHom c m).op (Phi f a (c.map e)) = _
    rw [map_Phi f a (c.map e) _ (e m) fun y ↦ by
      change e (c ((pcHom c m).left y)) = e m
      rw [apply_pcHom]]
    rfl
  rw [this]
  refine (hf V a).comp ⟨fun c c' h ↦ ?_, fun c ↦ ⟨c.map e.symm, ?_⟩⟩
  · ext y
    exact e.injective (DFunLike.congr_fun h y)
  · ext y
    simp

/-- The inverse `Γ(L, W) ≃ LocallyConstant W M₀` of a frame `g`. -/
def frInv {N₀ : Type u} [AddCommGroup N₀] {W : X.Etale} {g : N₀ →+ Γs L W} (hg : IsFrame g) :
    Γs L W ≃+ LocallyConstant W.left N₀ :=
  (AddEquiv.ofBijective (PhiHom g (𝟙 W)) (hg W (𝟙 W))).symm

lemma Phi_frInv {N₀ : Type u} [AddCommGroup N₀] {W : X.Etale} {g : N₀ →+ Γs L W}
    (hg : IsFrame g) (s : Γs L W) : Phi g (𝟙 W) (frInv hg s) = s :=
  (AddEquiv.ofBijective (PhiHom g (𝟙 W)) (hg W (𝟙 W))).apply_symm_apply s

/-- Evaluation at `y` of a frame `f` written in the frame `g`. -/
def frEval {M₀ N₀ : Type u} [AddCommGroup M₀] [AddCommGroup N₀] {W : X.Etale}
    (f : M₀ →+ Γs L W) {g : N₀ →+ Γs L W} (hg : IsFrame g) (y : W.left) : M₀ →+ N₀ :=
  (LocallyConstant.evalAddMonoidHom y).comp ((frInv hg).toAddMonoidHom.comp f)

lemma injective_frEval {M₀ N₀ : Type u} [AddCommGroup M₀] [AddCommGroup N₀] {W : X.Etale}
    {f : M₀ →+ Γs L W} (hf : IsFrame f) {g : N₀ →+ Γs L W} (hg : IsFrame g) (y : W.left) :
    Function.Injective (frEval f hg y) := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  let c := frInv hg (f d)
  have hd' : c y = 0 := hd
  obtain ⟨k, y', hy'⟩ := pc_cover c y
  have hk : k = 0 := by rw [← apply_pcHom c k y', hy']; exact hd'
  subst hk
  have h1 : L.obj.map (pcHom c 0).op (f d) = 0 := by
    rw [← Phi_frInv hg (f d), map_Phi g (𝟙 W) c _ 0 (apply_pcHom c 0), map_zero, map_zero]
  have h2 : Phi f (pcHom c 0) (LocallyConstant.const _ d) = Phi f (pcHom c 0) 0 := by
    rw [Phi_const, Phi_zero, h1]
  have h3 := (hf _ (pcHom c 0)).1 h2
  exact DFunLike.congr_fun h3 y'

theorem nonempty_addEquiv_of_frames {M₀ N₀ : Type u} [AddCommGroup M₀] [AddCommGroup N₀]
    [Finite M₀] [Finite N₀] {W : X.Etale} (y : W.left)
    {f : M₀ →+ Γs L W} (hf : IsFrame f) {g : N₀ →+ Γs L W} (hg : IsFrame g) :
    Nonempty (M₀ ≃+ N₀) := by
  have hF := injective_frEval hf hg y
  have hG := injective_frEval hg hf y
  have hcard : Nat.card N₀ ≤ Nat.card M₀ := Nat.card_le_card_of_injective _ hG
  exact ⟨AddEquiv.ofBijective _ (hF.bijective_of_nat_card_le hcard)⟩

end WeilConjectures.TraceFormula.Finiteness


