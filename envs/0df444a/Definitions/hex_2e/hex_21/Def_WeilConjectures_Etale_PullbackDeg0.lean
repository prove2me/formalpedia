-- Prove2me | Definitions.hex_2e.hex_21.Def_WeilConjectures_Etale_PullbackDeg0
-- name    : WeilConjectures_Etale_PullbackDeg0
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:25:10.333813+00:00
-- url     : https://prove2.me/theorems/2e213d6a-e527-5787-bbd5-54c62b4c5505
-- title:
--   Pullback on étale cohomology in degree zero
-- statement:
--   Under $H^0(Y,F)\simeq F(Y)$, the pullback map $H^0(Y,F)\to H^0(Y',G)$ given by $\beta:F\to g_*G$ is $s\mapsto\beta(s)$ restricted to $Y'$ (`equiv₀_pullbackCoeff`); auxiliary lemmas on the constant-sheaf adjunction.
-- source:
--   Formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_36.hex_86.Def_WeilConjectures_Etale_ExtNatIso
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_49.hex_56.Def_WeilConjectures_Etale_GmPushforwardComparisonComplement
import Definitions.hex_e7.hex_8f.Def_WeilConjectures_Etale_Kummer
import Definitions.hex_d9.hex_a3.Def_WeilConjectures_Etale_KummerTower
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback on étale cohomology in degree zero -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

lemma constAdj_homEquiv_of {X : Scheme.{0}} {T : SmallEtaleSite X} (hT : IsTerminal T) (A : Ab.{1})
    (F : SmallEtaleAbelianSheaf X) (f : const X A ⟶ F) :
    (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} hT).homEquiv A F f =
      (constAdj X).homEquiv A F f ≫ F.obj.map (terminal.from T).op := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change (toSheafify _ _).app (op T) ≫ f.hom.app (op T) =
    ((toSheafify _ _).app (op (⊤_ _)) ≫ f.hom.app (op (⊤_ _))) ≫ F.obj.map (terminal.from T).op
  have h2 := (toSheafify (smallEtaleSiteTopology X) ((Functor.const _).obj A)).naturality
    (terminal.from T).op
  simp only [Functor.const_obj_map, Category.id_comp] at h2
  have h1 := f.hom.naturality (terminal.from T).op
  refine (congrArg (· ≫ f.hom.app (op T)) h2).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (_ ≫ ·) h1

lemma equiv₀_mk₀ {X : Scheme.{0}} {T : SmallEtaleSite X} (hT : IsTerminal T)
    (F : SmallEtaleAbelianSheaf X) (f : const X (AddCommGrpCat.of (ULift ℤ)) ⟶ F) :
    Sheaf.H.equiv₀ F hT (Ext.mk₀ f) =
      (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} hT).homEquiv _ F f (ULift.up 1) := by
  have h : Ext.addEquiv₀ (Ext.mk₀ f) = f := (Ext.mk₀_bijective _ _).1 (Ext.mk₀_addEquiv₀_apply _)
  simp only [Sheaf.H.equiv₀, AddEquiv.trans_apply, h, Adjunction.homAddEquiv_apply,
    AddCommGrpCat.uliftZMultiplesAddEquiv_apply]
  rw [AddEquiv.symm_apply_eq]
  ext ⟨n⟩
  simp only [uliftZMultiplesHom, AddCommGrpCat.homAddEquiv]
  conv_lhs => rw [show (⟨n⟩ : ULift ℤ) = n • (⟨1⟩ : ULift ℤ) from ULift.ext _ _ (by simp),
    map_zsmul]
  simp [AddEquiv.addMonoidHomCongrLeftEquiv]
  rfl

lemma homEquiv_constIso_inv {G : SmallEtaleAbelianSheaf Y'} (A : Ab.{1})
    (X : (smallEtalePullback g).obj (const Y A) ⟶ G) :
    (constAdj Y').homEquiv A G ((constIso g A).inv ≫ X) =
      (constAdj Y).homEquiv A _ ((adjG g).homEquiv _ _ X) ≫
        (smallEtalePushforwardTerminalSectionsIso g).hom.app G := by
  rw [Adjunction.homEquiv_unit (constAdj Y'), ← betaConst_unit g A, Category.assoc]
  erw [← (smallEtalePushforwardTerminalSectionsIso g).hom.naturality ((constIso g A).inv ≫ X)]
  rw [Functor.comp_map, ← Category.assoc, ← Adjunction.homEquiv_naturality_right]
  congr 2
  rw [betaConst, ← Adjunction.homEquiv_naturality_right, Iso.hom_inv_id_assoc]

end WeilConjectures.Etale


