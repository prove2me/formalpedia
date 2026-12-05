-- Prove2me | Definitions.hex_2f.hex_a7.Def_WeilConjectures_P1Proper_HigherDirectImageExactness
-- name    : WeilConjectures_P1Proper_HigherDirectImageExactness
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T09:33:30.270298+00:00
-- url     : https://prove2.me/theorems/2fa730fa-54eb-47b0-928a-528781ef6aaf
-- title:
--   Exactness properties of higher direct images
-- statement:
--   Let $(C,J)$ be a site as for the free abelian sheaf, $\Phi\colon C'\to C$ a functor, and $0\to G_1\to G_2\to G_3\to0$ a short exact sequence of abelian sheaves on $C$. Write $\mathcal H^q(G)$ for the presheaf $U\mapsto\operatorname{Ext}^q(\mathbb Z[\Phi U],G)$.
--
--   - $\mathcal H^q$ is an additive functor of $G$, and there is a boundary morphism of presheaves $\delta\colon\mathcal H^q(G_3)\to\mathcal H^{q+1}(G_1)$ composing to zero with the neighbouring maps.
--   - The sequences $\mathcal H^q(G_1)\to\mathcal H^q(G_2)\to\mathcal H^q(G_3)$ and $\mathcal H^q(G_3)\xrightarrow{\delta}\mathcal H^{q+1}(G_1)\to\mathcal H^{q+1}(G_2)$ are exact sequences of presheaves. (Exactness of a sequence of functors to abelian groups is checked objectwise.)
--   - For a morphism of schemes $f\colon Y\to X$ and a short exact sequence on $Y$: $R^qf_*$ is additive, $R^qf_*G_1\to R^qf_*G_2\to R^qf_*G_3$ is exact, and so is $R^qf_*G_3\xrightarrow{\delta}R^{q+1}f_*G_1\to R^{q+1}f_*G_2$.
--
--   Exactness at $R^qf_*G_3$ (between $R^qf_*G_2$ and the boundary) is not stated in this bundle.
-- source:
--   Standard homological algebra; no numbered statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_a0.hex_9d.Def_WeilConjectures_Etale_ExtAdjunction
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exactness properties of higher direct images -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.JShriek

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u v

lemma exact_of_evaluation {D : Type*} [Category* D] (S : ShortComplex (D ⥤ AddCommGrpCat.{v}))
    (h : ∀ U, (S.map ((evaluation D AddCommGrpCat.{v}).obj U)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun U ↦ ?_
  exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 (h U))
    (S.mapHomologyIso ((evaluation D AddCommGrpCat.{v}).obj U)).symm

section Generic

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {C' : Type (u + 1)} [Category.{u} C'] (Φ : C' ⥤ C)
  {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)

/-- The relative cohomology presheaf is an additive functor of the sheaf. -/
instance relH_additive (q : ℕ) : (relH J Φ q).Additive where
  map_add {G G'} {φ ψ} := by
    ext U x
    change x.comp (Ext.mk₀ (φ + ψ)) (add_zero q) =
      x.comp (Ext.mk₀ φ) (add_zero q) + x.comp (Ext.mk₀ ψ) (add_zero q)
    rw [Ext.mk₀_add, Ext.comp_add]

/-- The boundary morphism of relative cohomology presheaves attached to a short exact sequence of sheaves. -/
def deltaPre (q : ℕ) : (relH J Φ q).obj S.X₃ ⟶ (relH J Φ (q + 1)).obj S.X₁ where
  app U := AddCommGrpCat.ofHom (hS.extClass.postcomp (freeSheaf J (Φ.obj U.unop)) rfl)
  naturality {U U'} g := by
    ext x
    change ((Ext.mk₀ ((freeSheafFunctor J).map (Φ.map g.unop))).comp x (zero_add q)).comp
        hS.extClass rfl =
      (Ext.mk₀ ((freeSheafFunctor J).map (Φ.map g.unop))).comp (x.comp hS.extClass rfl)
        (zero_add (q + 1))
    rw [Ext.comp_assoc _ _ _ (zero_add q) rfl (by omega)]

include hS in
lemma map_g_deltaPre (q : ℕ) :
    (relH J Φ q).map S.g ≫ deltaPre J Φ hS q = 0 := by
  ext U x
  change (x.comp (Ext.mk₀ S.g) (add_zero q)).comp hS.extClass rfl = 0
  rw [Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]

include hS in
lemma deltaPre_map_f (q : ℕ) :
    deltaPre J Φ hS q ≫ (relH J Φ (q + 1)).map S.f = 0 := by
  ext U x
  change (x.comp hS.extClass rfl).comp (Ext.mk₀ S.f) (add_zero (q + 1)) = 0
  rw [Ext.comp_assoc_of_third_deg_zero, ShortComplex.ShortExact.extClass_comp, Ext.comp_zero]

/-- The short complex of relative cohomology presheaves in degree `q` attached to a short complex of sheaves. -/
abbrev scPre₂ (S : ShortComplex (Sheaf J Ab.{u + 1})) (q : ℕ) : ShortComplex (C'ᵒᵖ ⥤ Ab.{u + 1}) :=
  S.map (relH J Φ q)

/-- The short complex of presheaves formed by the map from the second to the third term in degree `q` and the boundary. -/
abbrev scPre₃ (q : ℕ) : ShortComplex (C'ᵒᵖ ⥤ Ab.{u + 1}) :=
  ShortComplex.mk _ _ (map_g_deltaPre J Φ hS q)

/-- The short complex of presheaves formed by the boundary and the map from the first to the second term in degree `q + 1`. -/
abbrev scPre₁ (q : ℕ) : ShortComplex (C'ᵒᵖ ⥤ Ab.{u + 1}) :=
  ShortComplex.mk _ _ (deltaPre_map_f J Φ hS q)

include hS in
lemma scPre₂_exact (q : ℕ) : (scPre₂ J Φ S q).Exact := by
  refine exact_of_evaluation _ fun U ↦ ?_
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  exact Ext.covariant_sequence_exact₂ _ hS x hx

lemma scPre₁_exact (q : ℕ) : (scPre₁ J Φ hS q).Exact := by
  refine exact_of_evaluation _ fun U ↦ ?_
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  exact Ext.covariant_sequence_exact₁ _ hS x hx rfl

end Generic

section Higher

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {S : ShortComplex (SmallEtaleAbelianSheaf Y)}
  (hS : S.ShortExact)

/-- The higher direct image is an additive functor. -/
instance higherDirectImage_additive (q : ℕ) : (higherDirectImage f q).Additive :=
  inferInstanceAs (relH (smallEtaleSiteTopology Y) (smallEtaleBaseChange f) q ⋙
    presheafToSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).Additive

include hS in

theorem exact₂ (q : ℕ) : (S.map (higherDirectImage f q)).Exact :=
  (scPre₂_exact (smallEtaleSiteTopology Y) (smallEtaleBaseChange f) hS q).map
    (presheafToSheaf (smallEtaleSiteTopology X) Ab.{u + 1})

/-- The short complex of higher direct images formed by the map to the third term in degree `q` and the boundary. -/
abbrev sc₃ (q : ℕ) : ShortComplex (SmallEtaleAbelianSheaf X) :=
  (scPre₃ (smallEtaleSiteTopology Y) (smallEtaleBaseChange f) hS q).map
    (presheafToSheaf (smallEtaleSiteTopology X) Ab.{u + 1})

/-- The short complex of higher direct images formed by the boundary and the map from the first term in degree `q + 1`. -/
abbrev sc₁ (q : ℕ) : ShortComplex (SmallEtaleAbelianSheaf X) :=
  (scPre₁ (smallEtaleSiteTopology Y) (smallEtaleBaseChange f) hS q).map
    (presheafToSheaf (smallEtaleSiteTopology X) Ab.{u + 1})

theorem exact₁ (q : ℕ) : (sc₁ f hS q).Exact :=
  (scPre₁_exact (smallEtaleSiteTopology Y) (smallEtaleBaseChange f) hS q).map _

end Higher

end WeilConjectures.P1Proper.JShriek


