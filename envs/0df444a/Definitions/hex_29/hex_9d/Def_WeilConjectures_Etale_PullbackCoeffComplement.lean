-- Prove2me | Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
-- name    : WeilConjectures_Etale_PullbackCoeffComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:47:21.300914+00:00
-- url     : https://prove2.me/theorems/299dfdc7-a31b-5dd1-aa31-fd5ed9ffaf5d
-- title:
--   Pullback on étale cohomology with arbitrary coefficients
-- statement:
--   For $g:Y'\to Y$ and $\beta:F\to g_*G$, `pullbackCoeff g β` is the induced map $H^i(Y,F)\to H^i(Y',G)$. Pullback with constant coefficients is the case $\beta=\beta_A$ (`pullbackH_eq_coeff`), and the construction is natural in $(F,G,\beta)$ (`pullbackCoeff_naturality`).
--
--   **Formalization Note.** A complement to the published file `WeilConjectures_Etale_PullbackCoeff`, holding declarations of the same source module that the published file lacks.
-- source:
--   Formulation of this project (SGA 4, Exp. V, §4). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_36.hex_86.Def_WeilConjectures_Etale_ExtNatIso
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_e7.hex_8f.Def_WeilConjectures_Etale_Kummer
import Definitions.hex_d9.hex_a3.Def_WeilConjectures_Etale_KummerTower
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback on étale cohomology with arbitrary coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)

theorem pullbackH_eq_coeff (A : Ab.{u + 1}) (i : ℕ) :
    pullbackH g A i = pullbackCoeff g (betaConst g A) i := by
  ext e
  simp only [pullbackH, pullbackCoeff, flat, betaConst, Equiv.symm_apply_apply,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]

theorem pullbackCoeff_naturality {F₁ F₂ : SmallEtaleAbelianSheaf Y}
    {G₁ G₂ : SmallEtaleAbelianSheaf Y'} (φ : F₁ ⟶ F₂) (ψ : G₁ ⟶ G₂)
    (β₁ : F₁ ⟶ (smallEtalePushforward g).obj G₁) (β₂ : F₂ ⟶ (smallEtalePushforward g).obj G₂)
    (h : φ ≫ β₂ = β₁ ≫ (smallEtalePushforward g).map ψ) (i : ℕ) (e : F₁.H i) :
    pullbackCoeff g β₂ i (Sheaf.H.map φ i e) = Sheaf.H.map ψ i (pullbackCoeff g β₁ i e) := by
  have hflat : (smallEtalePullback g).map φ ≫ flat g β₂ = flat g β₁ ≫ ψ := by
    rw [flat, flat, ← Adjunction.homEquiv_naturality_left_symm, h,
      Adjunction.homEquiv_naturality_right_symm]
  simp only [pullbackCoeff, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Sheaf.H.map_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, hflat]

variable {S : ShortComplex (SmallEtaleAbelianSheaf Y)} {S' : ShortComplex (SmallEtaleAbelianSheaf Y')}
  (hS : S.ShortExact) (hS' : S'.ShortExact)
  (β₁ : S.X₁ ⟶ (smallEtalePushforward g).obj S'.X₁) (β₂ : S.X₂ ⟶ (smallEtalePushforward g).obj S'.X₂)
  (β₃ : S.X₃ ⟶ (smallEtalePushforward g).obj S'.X₃)
  (h₁₂ : S.f ≫ β₂ = β₁ ≫ (smallEtalePushforward g).map S'.f)
  (h₂₃ : S.g ≫ β₃ = β₂ ≫ (smallEtalePushforward g).map S'.g)

end WeilConjectures.Etale


