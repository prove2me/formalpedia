-- Prove2me | Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
-- name    : WeilConjectures_Etale_GmPushforwardComparison
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T21:04:55.019157+00:00
-- url     : https://prove2.me/theorems/34a09f29-15de-4ef1-a6af-f13dd3c6462e
-- title:
--   The comparison maps $\mathbb G_m\to g_*\mathbb G_m$ and $\mu_n\to g_*\mu_n$ on small étale sites
-- statement:
--   Let $g:Y'\to Y$ be a morphism of schemes (universe $0$), with small étale sites and sheaves of abelian groups in `Ab.{1}`.
--
--   - The base change functor from étale $Y$-schemes to étale $Y'$-schemes comes with the first projections $U\times_YY'\to U$, natural in $U$.
--   - The map $\beta:\mathbb G_{m,Y}\to g_*\mathbb G_{m,Y'}$ given on an étale $U\to Y$ by pulling back units along $U\times_YY'\to U$; it commutes with multiplication by $n$.
--   - The induced map $\mu_{n,Y}\to g_*\mu_{n,Y'}$ on kernels of multiplication by $n$.
--   - The pushforward $g_*$ is additive, preserves kernels (limits over parallel pairs) and monomorphisms (three instances).
--
--   The file also declares section variables (fields $K,K'$, structure maps, a primitive root of unity) that no declaration uses; they carry no statement.
--
--   **Formalization Note.** The constant-sheaf adjunction on the small étale site is recorded as an abbreviation. The three instances follow from $g_*$ being a right adjoint; they are named `additive_smallEtalePushforward`, `preservesLimitsOfShape_walkingParallelPair_smallEtalePushforward` and `preservesMonomorphisms_smallEtalePushforward`.
-- source:
--   Auxiliary construction of this formalization (the sheaves $\mathbb G_m$ and $\mu_n$ on the small étale site are those of `Gm`). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_36.hex_86.Def_WeilConjectures_Etale_ExtNatIso
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The comparison maps $\mathbb G_m\to g_*\mathbb G_m$ and $\mu_n\to g_*\mu_n$ on small étale sites -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open private smallEtalePullbackConstantAdjunction from Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

/-- The constant-sheaf adjunction on the small étale site of `Y`, with values in `Ab.{1}`. -/
abbrev constAdj (Y : Scheme.{0}) :=
  constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal

lemma bc_map_fst {U V : Y.Etale} (h : V ⟶ U) :
    ((smallEtaleBaseChange g).map h).left ≫ pullback.fst U.hom g = pullback.fst V.hom g ≫ h.left := by
  unfold smallEtaleBaseChange
  exact pullback.lift_fst _ _ _

/-- The first projections `U ×_Y Y' ⟶ U`, as a natural transformation from base change followed by the forgetful functor. -/
def bcFst : smallEtaleBaseChange g ⋙ etaleToScheme Y' ⟶ etaleToScheme Y where
  app V := pullback.fst V.hom g
  naturality {V U} h := by
    change ((smallEtaleBaseChange g).map h).left ≫ pullback.fst U.hom g = _
    rw [bc_map_fst]
    rfl

/-- The map from `Gm Y` to the pushforward of `Gm Y'`, pulling back units along `U ×_Y Y' ⟶ U`. -/
def betaGm : Gm Y ⟶ (smallEtalePushforward g).obj (Gm Y') :=
  ObjectProperty.homMk (Functor.whiskerRight (NatTrans.op (bcFst g)) (Scheme.Γ ⋙ unitsAb))

/-- The pushforward of abelian sheaves on small étale sites is additive. Registered as an instance. -/
instance additive_smallEtalePushforward : (smallEtalePushforward g).Additive := by
  have := (adjG g).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

lemma betaGm_nsmul (n : ℕ) :
    (n • 𝟙 (Gm Y)) ≫ betaGm g = betaGm g ≫ (smallEtalePushforward g).map (n • 𝟙 (Gm Y')) := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.comp_nsmul,
    Preadditive.nsmul_comp, Category.id_comp, Category.comp_id]

/-- The pushforward of abelian sheaves on small étale sites preserves kernels. Registered as an instance. -/
instance preservesLimitsOfShape_walkingParallelPair_smallEtalePushforward : PreservesLimitsOfShape WalkingParallelPair (smallEtalePushforward g) := by
  have := (adjG g).rightAdjoint_preservesLimits
  infer_instance

/-- The induced map from `mu Y n` to the pushforward of `mu Y' n`. -/
def betaMu (n : ℕ) : mu Y n ⟶ (smallEtalePushforward g).obj (mu Y' n) :=
  kernel.lift ((smallEtalePushforward g).map (n • 𝟙 (Gm Y'))) (kernel.ι _ ≫ betaGm g) (by
    rw [Category.assoc, ← betaGm_nsmul, kernel.condition_assoc, zero_comp]) ≫
    (PreservesKernel.iso (smallEtalePushforward g) (n • 𝟙 (Gm Y'))).inv

variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K →+* K') (hgc : g ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ))

variable (N : ℕ) [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hζ' : IsPrimitiveRoot (ρ ζ) N)

/-- The pushforward of abelian sheaves on small étale sites preserves monomorphisms. Registered as an instance. -/
instance preservesMonomorphisms_smallEtalePushforward : (smallEtalePushforward g).PreservesMonomorphisms := by
  have := (adjG g).rightAdjoint_preservesLimits
  infer_instance

end WeilConjectures.Etale


