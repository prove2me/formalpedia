-- Prove2me | Definitions.hex_c4.hex_cc.Def_WeilConjectures_TraceFormula_FinitenessCoverRestr
-- name    : WeilConjectures_TraceFormula_FinitenessCoverRestr
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:49.441488+00:00
-- url     : https://prove2.me/theorems/c4cce641-7826-50b4-a1d7-1c871f46ed75
-- title:
--   Frames and restriction along an étale map
-- statement:
--   For an étale $j:U\to X$: `Lr j L` $=j^*L$; `liftObj`, `liftHom`, `liftIso` lift étale objects over $X$ with a map into the image of $U$ to étale objects over $U$; restriction of frames commutes with these lifts (`Phi_restr`, `frRes_restr`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a7.hex_73.Def_WeilConjectures_TraceFormula_FinitenessCoverFrame

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Frames and restriction along an étale map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X U : Scheme.{u}} (j : U ⟶ X) [AlgebraicGeometry.Etale j]

variable (L : SmallEtaleAbelianSheaf X) {M₀ : Type u} [AddCommGroup M₀]

/-- The restriction `j^* L` of `L` along the étale map `j`. -/
abbrev Lr : SmallEtaleAbelianSheaf U := (restr j).obj L

lemma Phi_restr {W : U.Etale} (f : M₀ →+ Γs (Lr j L) W) {V : U.Etale} (a : V ⟶ W)
    (c : LocallyConstant V.left M₀) :
    Phi (L := Lr j L) f a c = Phi (L := L) (W := (etaleMap j).obj W) f ((etaleMap j).map a) c := by
  symm
  refine eq_Phi (L := Lr j L) f a c _ fun m ↦ ?_
  exact (Phi_spec (L := L) (W := (etaleMap j).obj W) f ((etaleMap j).map a) c m).trans (by
    rw [show pcHom (V := (etaleMap j).obj V) c m ≫ (etaleMap j).map a =
      (etaleMap j).map (pcHom c m ≫ a) from ((etaleMap j).map_comp (pcHom c m) a).symm]
    rfl)

lemma frRes_restr {W W' : U.Etale} (f : M₀ →+ Γs (Lr j L) W) (h : W' ⟶ W) :
    frRes (L := Lr j L) f h = frRes (L := L) (W := (etaleMap j).obj W) f ((etaleMap j).map h) :=
  rfl

/-- An étale object over `X` mapping into the image of `W` as an étale object over `U`. -/
def liftObj {V : X.Etale} {W : U.Etale} (a : V ⟶ (etaleMap j).obj W) : U.Etale :=
  MorphismProperty.Over.mk ⊤ (a.left ≫ W.hom) (by
    have : AlgebraicGeometry.Etale ((a.left ≫ W.hom) ≫ j) := by
      rw [Category.assoc]
      have h := MorphismProperty.Over.w a
      change a.left ≫ W.hom ≫ j = V.hom at h
      rw [h]
      exact V.prop
    exact AlgebraicGeometry.Etale.of_comp _ j)

/-- The map from `liftObj j a` to `W`. -/
def liftHom {V : X.Etale} {W : U.Etale} (a : V ⟶ (etaleMap j).obj W) : liftObj j a ⟶ W :=
  MorphismProperty.Over.homMk a.left rfl trivial

/-- Pushing `liftObj j a` back to `X` recovers `V`. -/
def liftIso {V : X.Etale} {W : U.Etale} (a : V ⟶ (etaleMap j).obj W) :
    (etaleMap j).obj (liftObj j a) ≅ V :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ V.hom = (a.left ≫ W.hom) ≫ j
    rw [Category.id_comp, Category.assoc]
    exact (MorphismProperty.Over.w a).symm)

lemma liftIso_inv_comp {V : X.Etale} {W : U.Etale} (a : V ⟶ (etaleMap j).obj W) :
    (liftIso j a).inv ≫ (etaleMap j).map (liftHom j a) = a := by
  apply MorphismProperty.Over.Hom.ext
  change 𝟙 _ ≫ a.left = a.left
  rw [Category.id_comp]

lemma bijective_map_iso {W W' : X.Etale} (e : W' ≅ W) :
    Function.Bijective (L.obj.map e.hom.op : Γs L W → Γs L W') := by
  refine ⟨Function.LeftInverse.injective (g := L.obj.map e.inv.op) fun s ↦ ?_,
    Function.RightInverse.surjective (g := L.obj.map e.inv.op) fun s ↦ ?_⟩
  · rw [map_map, Iso.inv_hom_id, op_id, L.obj.map_id]; rfl
  · rw [map_map, Iso.hom_inv_id, op_id, L.obj.map_id]; rfl

end WeilConjectures.TraceFormula.Finiteness


