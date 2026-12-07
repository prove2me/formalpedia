-- Prove2me | Definitions.hex_14.hex_1c.Def_WeilConjectures_Etale_FrobeniusTrivialCohomology
-- name    : WeilConjectures_Etale_FrobeniusTrivialCohomology
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T23:35:01.363016+00:00
-- url     : https://prove2.me/theorems/141cda64-a23d-491a-99df-33e249128c4d
-- title:
--   The $q$-power Frobenius of a scheme over $\mathbb F_q$ acts trivially on its étale site and on étale cohomology with constant coefficients
-- statement:
--   Let $k$ be a finite field of characteristic $p$ with $q$ elements, $Y$ a scheme over $\operatorname{Spec}k$ and $\mathrm{Fr}=\mathrm{Fr}_Y$ its $q$-power Frobenius (as in `RelativeFrobeniusEtale`).
--
--   - **On the étale site.** Base change along $\mathrm{Fr}$, $U\mapsto U\times_{Y,\mathrm{Fr}}Y$, is isomorphic to the identity functor of the small étale site of $Y$, the isomorphism at $U$ being the relative Frobenius $U\to U\times_{Y,\mathrm{Fr}}Y$ (an isomorphism since $U\to Y$ is étale), naturally in $U$.
--   - **On sheaves.** Consequently the pushforward $\mathrm{Fr}_*$ and the pullback $\mathrm{Fr}^*$ of abelian sheaves on $Y_{\mathrm{et}}$ are isomorphic to the identity functor; under these isomorphisms the comparison of global sections and the isomorphism $\mathrm{Fr}^*\underline A\cong\underline A$ for constant sheaves are the obvious ones.
--   - **On cohomology.** For every abelian group $A$ and every $i$, the pullback $\mathrm{Fr}^*:H^i(Y_{\mathrm{et}},\underline A)\to H^i(Y_{\mathrm{et}},\underline A)$ is the identity.
--
--   This is the $q$-power ($k$-linear) form of the Baffling Theorem, proved as in the source: $\mathrm{Fr}$ induces the identity on the étale site up to the canonical isomorphisms.
--
--   **Formalization Note.** Schemes live in universe $0$, $k$ in `Type`, coefficients in `Ab.{1}`. A private lemma of `ConstantPullback` (the description of $\mathrm{Fr}^*\underline A\cong\underline A$ through adjunctions) is opened in the file.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Lemma 3.2 (tag 03SP), p. 2, and Theorem 3.3 (The Baffling Theorem, tag 03SN), pp. 2–3. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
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
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_4f.hex_d3.Def_FiniteFields_Dwork_Foundations
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius
import Definitions.hex_8a.hex_50.Def_FiniteFields_Schemes_GeneralFrobeniusNaturality
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_36.hex_86.Def_WeilConjectures_Etale_ExtNatIso
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_c1.hex_c0.Def_WeilConjectures_Etale_RelativeFrobeniusEtale
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The $q$-power Frobenius of a scheme over $\mathbb F_q$ acts trivially on its étale site and on étale cohomology with constant coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open private smallEtalePullbackConstantIso_eq_leftAdjointCompIso from Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {Y : Scheme.{0}} (s : Y ⟶ Spec (.of k))

lemma baseChange_map_fst' {U V : Y.Etale} (h : V ⟶ U) :
    ((smallEtaleBaseChange (Fr p (Over.mk s))).map h).left ≫
        pullback.fst U.hom (Fr p (Over.mk s)) =
      pullback.fst V.hom (Fr p (Over.mk s)) ≫ h.left := by
  unfold smallEtaleBaseChange
  exact pullback.lift_fst _ _ _

lemma baseChange_map_snd' {U V : Y.Etale} (h : V ⟶ U) :
    ((smallEtaleBaseChange (Fr p (Over.mk s))).map h).left ≫
        pullback.snd U.hom (Fr p (Over.mk s)) =
      pullback.snd V.hom (Fr p (Over.mk s)) := by
  unfold smallEtaleBaseChange
  exact pullback.lift_snd _ _ _

lemma Fr_naturality {U V : Y.Etale} (h : V ⟶ U) :
    Fr p (overK s V) ≫ h.left = h.left ≫ Fr p (overK s U) := by
  have hw : h.left ≫ U.hom = V.hom := MorphismProperty.Over.w h
  have := FiniteFields.Schemes.qPowerFrobenius_naturality p
    (Over.homMk h.left (by
      change h.left ≫ U.hom ≫ s = V.hom ≫ s
      rw [← Category.assoc, hw]) : overK s V ⟶ overK s U) 1
  exact congrArg CommaMorphism.left this

/-- Base change along the `q`-power Frobenius of `Y` is isomorphic to the identity of the small étale site, through the relative Frobenius. -/
def baseChangeFrIso : smallEtaleBaseChange (Fr p (Over.mk s)) ≅ 𝟭 (SmallEtaleSite Y) :=
  (NatIso.ofComponents (fun U ↦
    MorphismProperty.Over.isoMk (@asIso _ _ _ _ (relFrob p s U) (isIso_relFrob p s U))
      (relFrob_snd p s U))
    (fun {V U} h ↦ by
      apply MorphismProperty.Over.Hom.ext
      change h.left ≫ relFrob p s U = relFrob p s V ≫ _
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, relFrob_fst]
        erw [baseChange_map_fst']
        rw [relFrob_fst_assoc]
        exact (Fr_naturality p s h).symm
      · rw [Category.assoc, Category.assoc, relFrob_snd]
        erw [baseChange_map_snd']
        rw [relFrob_snd]
        exact MorphismProperty.Over.w h)).symm

/-- The pushforward of abelian sheaves along the `q`-power Frobenius of `Y` is isomorphic to the identity. -/
def pushforwardFrIso : smallEtalePushforward (Fr p (Over.mk s)) ≅ 𝟭 _ :=
  haveI : (smallEtaleBaseChange (Fr p (Over.mk s))).IsContinuous (smallEtaleSiteTopology Y)
      (smallEtaleSiteTopology Y) := smallEtaleBaseChange_isContinuous (Fr p (Over.mk s))
  Functor.sheafPushforwardContinuousId' (baseChangeFrIso p s) Ab.{1} (smallEtaleSiteTopology Y)

/-- The pullback of abelian sheaves along the `q`-power Frobenius of `Y` is isomorphic to the identity. -/
def pullbackFrIso : smallEtalePullback (Fr p (Over.mk s)) ≅ 𝟭 _ :=
  Adjunction.leftAdjointIdIso (smallEtalePullbackPushforwardAdjunction _) (pushforwardFrIso p s)

set_option backward.defeqAttrib.useBackward true in
lemma terminalSectionsIso_Fr : smallEtalePushforwardTerminalSectionsIso (Fr p (Over.mk s)) =
    Functor.isoWhiskerRight (pushforwardFrIso p s)
        ((sheafSections (smallEtaleSiteTopology Y) Ab.{1}).obj
          (Opposite.op (⊤_ SmallEtaleSite Y))) ≪≫
      Functor.leftUnitor _ := by
  ext
  dsimp [smallEtalePushforwardTerminalSectionsIso, pushforwardFrIso]
  simp only [Functor.sheafPushforwardContinuousId'_hom_app_hom_app]
  congr
  exact (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange (Fr p (Over.mk s))) _).hom_ext _ _

lemma constantIso_Fr : smallEtalePullbackConstantIso (Fr p (Over.mk s)) =
    Functor.isoWhiskerLeft (constantSheaf (smallEtaleSiteTopology Y) Ab.{1}) (pullbackFrIso p s) ≪≫
      Functor.rightUnitor _ := by
  rw [smallEtalePullbackConstantIso_eq_leftAdjointCompIso]
  exact Adjunction.leftAdjointCompIso_comp_id _ _ _ _ (terminalSectionsIso_Fr p s)

theorem pullbackH_Fr (A : Ab.{1}) (i : ℕ) (e : SmallEtaleCohomology Y (const Y A) i) :
    pullbackH (Fr p (Over.mk s)) A i e = e := by
  have h1 : ∀ B : Ab.{1}, constIso (Fr p (Over.mk s)) B =
      (pullbackFrIso p s).app (const Y B) := fun B ↦ by
    ext1
    rw [constIso, constantIso_Fr]
    simp
  simp only [pullbackH, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h1]
  exact mapExactFunctor_conj _ (pullbackFrIso p s) e

end WeilConjectures.Etale


