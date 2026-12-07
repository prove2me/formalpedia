-- Prove2me | Definitions.hex_49.hex_56.Def_WeilConjectures_Etale_GmPushforwardComparisonComplement
-- name    : WeilConjectures_Etale_GmPushforwardComparisonComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:16:30.886834+00:00
-- url     : https://prove2.me/theorems/4956bbf6-2355-5e44-b208-fcfad052c02b
-- title:
--   Units and roots of unity under pullback of étale sheaves
-- statement:
--   For $g:Y'\to Y$: the comparison $A_Y\to g_*A_{Y'}$ sends constant sections to constant sections (`betaConst_unit`); the pullback of units $\mathbb G_{m,Y}\to g_*\mathbb G_{m,Y'}$ is given on sections by pulling back functions (`Gm.unit_betaGm`) and restricts to $\mu_n$ (`betaMu_ι`); the comparison with constant $\mathbb Z/N$ through a primitive root of unity is explicit (`phiGm_app_toSheafify`).
--
--   **Formalization Note.** A complement to the published file `WeilConjectures_Etale_GmPushforwardComparison`, holding declarations of the same source module that the published file lacks.
-- source:
--   Formulation of this project (SGA 4½, Arcata, II.2). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_e7.hex_8f.Def_WeilConjectures_Etale_Kummer
import Definitions.hex_d9.hex_a3.Def_WeilConjectures_Etale_KummerTower
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Units and roots of unity under pullback of étale sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open private smallEtalePullbackConstantAdjunction from Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

theorem betaConst_unit (A : Ab.{1}) :
    (constAdj Y).homEquiv A _ (betaConst g A) ≫
        (smallEtalePushforwardTerminalSectionsIso g).hom.app (const Y' A) =
      (constAdj Y').unit.app A := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app (smallEtalePullbackConstantAdjunction g)
    (constAdj Y') A
  change (smallEtalePullbackConstantAdjunction g).homEquiv _ _ (constIso g A).hom = _ at h
  rw [← h]
  unfold smallEtalePullbackConstantAdjunction
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  rfl

lemma Gm.unit_betaGm (V : Y.Etale) (s : ToType ((Gm Y).obj.obj (op V))) :
    ((Gm.unit Y' ((betaGm g).hom.app (op V) s) : Γ(((smallEtaleBaseChange g).obj V).left, ⊤))) =
      (pullback.fst V.hom g).appTop (Gm.unit Y s : Γ(V.left, ⊤)) :=
  rfl

@[reassoc]
lemma betaMu_ι (n : ℕ) : betaMu g n ≫ (smallEtalePushforward g).map (kernel.ι (n • 𝟙 (Gm Y'))) =
    kernel.ι (n • 𝟙 (Gm Y)) ≫ betaGm g := by
  rw [betaMu, Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]

lemma tsIso_app (F : SmallEtaleAbelianSheaf Y') (x) :
    ((smallEtalePushforwardTerminalSectionsIso g).hom.app F) x =
      F.obj.map (PreservesTerminal.iso (smallEtaleBaseChange g)).inv.op x :=
  rfl

lemma constAdj_homEquiv_apply {X : Scheme.{0}} (A : Ab.{1}) (F : SmallEtaleAbelianSheaf X)
    (f : const X A ⟶ F) (k : A) :
    (constAdj X).homEquiv A F f k = f.hom.app (op (⊤_ _))
      ((toSheafify (smallEtaleSiteTopology X) ((Functor.const _).obj A)).app (op (⊤_ _)) k) := by
  rw [Adjunction.homEquiv_unit]
  rfl

variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K →+* K') (hgc : g ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ))

variable (N : ℕ) [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hζ' : IsPrimitiveRoot (ρ ζ) N)

lemma phiGm_app_toSheafify {X : Scheme.{0}} {L : Type} [Field L] (s : X ⟶ Spec (.of L))
    {ξ : L} (hξ : IsPrimitiveRoot ξ N) (U : X.Etale) (k : ZN N) :
    (phiGm s N hξ).hom.app (op U) ((toSheafify (Scheme.smallEtaleTopology X)
      ((Functor.const X.Etaleᵒᵖ).obj (ZN N))).app (op U) k) = psiApp s N hξ U k := by
  have := congrArg (fun φ ↦ φ.app (op U) k) (toSheafify_phiGm s N hξ)
  exact this

end WeilConjectures.Etale


