-- Prove2me | Definitions.hex_36.hex_2b.Def_WeilConjectures_TraceFormula_CorollaryModEllLeray
-- name    : WeilConjectures_TraceFormula_CorollaryModEllLeray
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:54:09.982278+00:00
-- url     : https://prove2.me/theorems/362bfd84-07b9-5c82-b0e5-b71acea40432
-- title:
--   Ext groups against the constant sheaf, and homology of pushed-forward injective resolutions
-- statement:
--   - `extTopEquiv`: $\mathrm{Ext}^q(\mathbb Z_X,F)\cong H^q(X,F)$ for the free sheaf on the terminal object.
--   - `HIsoEquiv`: isomorphic sheaves have isomorphic cohomology.
--   - For $f:Y\to X$ and an injective resolution $R$ of $F$: the pushed-forward complex is strictly $\ge0$ (`isStrictlyGE_cxPush`), its $n$-th homology is $R^nf_*F$ (`homologyPushIso`) and its negative homology vanishes (`isZero_homologyPush_neg`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_63.hex_ac.Def_WeilConjectures_TraceFormula_ProjP1NInduction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ext groups against the constant sheaf, and homology of pushed-forward injective resolutions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite FiniteFields.Etale DerivedCategory

namespace WeilConjectures.TraceFormula.ModEll

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Hom

variable {X : Scheme.{0}}

/-- `Ext^q(ℤ_X, F) ≃ H^q(X, F)`, for the free sheaf on the terminal object. -/
def extTopEquiv (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F q ≃ F.H q :=
  let e := freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)
  { toFun := fun x ↦ (Ext.mk₀ e.inv).comp x (zero_add q)
    invFun := fun y ↦ (Ext.mk₀ e.hom).comp y (zero_add q)
    left_inv := fun x ↦ by
      simp only [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]
    right_inv := fun y ↦ by
      simp only [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp] }

/-- Cohomology groups of isomorphic sheaves are equivalent. -/
def HIsoEquiv {A B : SmallEtaleAbelianSheaf X} (e : A ≅ B) (q : ℕ) : A.H q ≃ B.H q where
  toFun x := x.comp (Ext.mk₀ e.hom) (add_zero q)
  invFun y := y.comp (Ext.mk₀ e.inv) (add_zero q)
  left_inv x := by simp [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  right_inv y := by simp [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

end Hom

section Leray

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

/-- The pushforward of an injective resolution is strictly concentrated in degrees `≥ 0`. Registered as an instance. -/
instance isStrictlyGE_cxPush {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F) :
    CochainComplex.IsStrictlyGE ((cxPush f).obj R.cochainComplex) 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact (smallEtalePushforward _).map_isZero (R.cochainComplex.isZero_of_isStrictlyGE 0 i hi)

/-- The `n`-th homology of the pushforward of an injective resolution of `F` is `R^n f_* F`. -/
def homologyPushIso {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F) (n : ℕ) :
    (homologyFunctor _ (n : ℤ)).obj (Q.obj ((cxPush f).obj R.cochainComplex)) ≅
      (higherDirectImage f n).obj F := by
  let K₀ := ((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex
  have := isIso_extendMapG_id (smallEtalePushforward f) ComplexShape.embeddingUpNat R.cocomplex
  let e₁ := (HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso
    (asIso (extendMapG (smallEtalePushforward f) ComplexShape.embeddingUpNat (𝟙 K₀)))
  exact (homologyFunctorFactors _ (n : ℤ)).app _ ≪≫ e₁ ≪≫
    K₀.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl ≪≫
    ((higherDirectImageIsoRightDerived f F n) ≪≫
      R.isoRightDerivedObj (smallEtalePushforward f) n).symm

lemma isZero_homologyPush_neg {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F) (i : ℤ)
    (hi : i < 0) : IsZero ((homologyFunctor _ i).obj (Q.obj ((cxPush f).obj R.cochainComplex))) := by
  have : (Q.obj ((cxPush f).obj R.cochainComplex)).IsGE 0 := inferInstance
  exact (DerivedCategory.isGE_iff _ 0).1 this i hi

end Leray

end WeilConjectures.TraceFormula.ModEll


