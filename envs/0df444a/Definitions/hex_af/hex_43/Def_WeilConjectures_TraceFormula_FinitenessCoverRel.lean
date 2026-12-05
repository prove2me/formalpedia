-- Prove2me | Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
-- name    : WeilConjectures_TraceFormula_FinitenessCoverRel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:54.868084+00:00
-- url     : https://prove2.me/theorems/af43ee73-dfbf-5b14-9d12-99ebb5fa03b7
-- title:
--   Relative representing objects of frames
-- statement:
--   - `RelRepr L M₀ U` (structure): an étale $P$ with $\pi:P\to U$ and a frame $z$ over $P$, such that maps into $P$ over $U$ are determined by the restriction of $z$, and every frame over an étale $W\to U$ comes from a map to $P$.
--   - `LocFramedOver L M₀ U`: $L$ has frames étale-locally around every point of $U$; implied by `LocFramed`.
--   - `toTopU`: a map to $U$ as a map to the terminal object of $U$'s site.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7c.hex_3d.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr3
import Definitions.hex_c4.hex_cc.Def_WeilConjectures_TraceFormula_FinitenessCoverRestr

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Relative representing objects of frames -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}}

/-- An étale `P ⟶ U` with a frame `z` that represents frames of `L` over étale objects of `U`. -/
structure RelRepr (L : SmallEtaleAbelianSheaf X) (M₀ : Type u) [AddCommGroup M₀] (U : X.Etale) where

  P : X.Etale

  π : P ⟶ U

  z : M₀ →+ Γs L P
  frame : IsFrame z
  inj : ∀ {W : X.Etale} (t₁ t₂ : W ⟶ P), t₁ ≫ π = t₂ ≫ π → frRes z t₁ = frRes z t₂ → t₁ = t₂
  surj : ∀ {W : X.Etale} (w : W ⟶ U) (f : M₀ →+ Γs L W), IsFrame f →
    ∃ t : W ⟶ P, t ≫ π = w ∧ frRes z t = f
  finite : IsFinite π.left

/-- `L` has frames with values in `M₀` étale-locally around every point of `U`. -/
def LocFramedOver (L : SmallEtaleAbelianSheaf X) (M₀ : Type u) [AddCommGroup M₀] (U : X.Etale) :
    Prop :=
  ∀ u : U.left, ∃ (W : X.Etale) (w : W ⟶ U) (f : M₀ →+ Γs L W), IsFrame f ∧ u ∈ Set.range w.left

lemma locFramedOver_of_locFramed {L : SmallEtaleAbelianSheaf X} {M₀ : Type u} [AddCommGroup M₀]
    (hL : LocFramed L M₀) (U : X.Etale) : LocFramedOver L M₀ U := by
  intro u
  obtain ⟨W, f, hf, w₀, hw₀⟩ := hL (U.hom u)
  obtain ⟨y, -, hy⟩ := LocConstU.exists_pt_pullback (toTop W) (toTop U) w₀ u hw₀
  exact ⟨pullback (toTop W) (toTop U), pullback.snd _ _, frRes f (pullback.fst _ _),
    hf.restrict _, y, hy⟩

/-- A map `W ⟶ U` viewed as a map to the terminal object of the small étale site of `U`. -/
def toTopU {U W : X.Etale} (w : W ⟶ U) : W ⟶ (etaleMap U.hom).obj (topEtale U.left) :=
  MorphismProperty.Over.homMk w.left (by
    change w.left ≫ 𝟙 _ ≫ U.hom = W.hom
    rw [Category.id_comp]
    exact MorphismProperty.Over.w w) trivial

variable (L : SmallEtaleAbelianSheaf X) {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]

end WeilConjectures.TraceFormula.Finiteness


