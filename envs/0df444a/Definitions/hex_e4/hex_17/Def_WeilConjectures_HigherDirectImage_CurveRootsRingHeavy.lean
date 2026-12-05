-- Prove2me | Definitions.hex_e4.hex_17.Def_WeilConjectures_HigherDirectImage_CurveRootsRingHeavy
-- name    : WeilConjectures_HigherDirectImage_CurveRootsRingHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:37:32.985021+00:00
-- url     : https://prove2.me/theorems/e417c4e0-b3f7-52e6-8029-5c5702ca5eea
-- title:
--   The isomorphism Z/N ≅ μ_N is compatible with pullback
-- statement:
--   For a morphism $g$ between schemes over rings with primitive $N$-th roots of unity $\zeta,\zeta'$ compatible under $g$, the isomorphisms $\mathbb Z/N\simeq\mu_N$ commute with pullback (`phiR_betaMu`), and so do the induced maps on étale cohomology (`H_map_phiR_pullbackH`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_HigherDirectImage_CurveRootsRing`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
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
import Theorems.hex_fa.hex_22.Thm_WeilConjectures_HigherDirectImage_Curve_phiGmR_betaGm
import Definitions.hex_6b.hex_bc.Def_WeilConjectures_HigherDirectImage_CurveRootsRing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The isomorphism Z/N ≅ μ_N is compatible with pullback -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Algebra

variable {R : Type} [CommRing R] (N : ℕ) [NeZero N] {ζ : R} (hζ : ζ ^ N = 1)
  (hζu : ∀ k : ℕ, 0 < k → k < N → IsUnit (ζ ^ k - 1))

end Algebra

variable {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of R))

variable (N : ℕ) [NeZero N] {ζ : R} (hζ : ζ ^ N = 1)
  (hζu : ∀ k : ℕ, 0 < k → k < N → IsUnit (ζ ^ k - 1))

section Cover

variable {U : X.Etale} (a : Γ(U.left, ⊤)ˣ) {B : CommRingCat.{0}} (j : Spec B ⟶ U.left) [Etale j]
  (k : ℕ)

variable (z : R)

end Cover

section Pullback

variable {Y : Scheme.{0}} (g : Y ⟶ X) {L : Type} [Field L] (c' : Y ⟶ Spec (.of L))
  (ρ : R →+* L) (hgc : g ≫ s = c' ≫ Spec.map (CommRingCat.ofHom ρ))

variable (hζ' : IsPrimitiveRoot (ρ ζ) N)

include hgc in

theorem phiR_betaMu :
    phiR s N hζ ≫ betaMu g N =
      betaConst g (ZN.{0} N) ≫ (smallEtalePushforward g).map (phi c' N hζ') := by
  rw [← cancel_mono ((smallEtalePushforward g).map (kernel.ι (N • 𝟙 (Gm Y)))), Category.assoc,
    betaMu_ι, ← Category.assoc, phiR_comp_ι, Category.assoc, ← Functor.map_comp, phi_comp_ι]
  exact phiGmR_betaGm s N hζ g c' ρ hgc hζ'

include hgc in

theorem H_map_phiR_pullbackH (i : ℕ) (x : (constZN X N).H i) :
    Sheaf.H.map (phi c' N hζ') i (pullbackH g (ZN.{0} N) i x) =
      pullbackCoeff g (betaMu g N) i (Sheaf.H.map (phiR s N hζ) i x) := by
  rw [pullbackH_eq_coeff]
  exact (pullbackCoeff_naturality g (phiR s N hζ) (phi c' N hζ') (betaConst g (ZN.{0} N))
    (betaMu g N) (phiR_betaMu s N hζ g c' ρ hgc hζ') i x).symm

end Pullback

end WeilConjectures.HigherDirectImage.Curve


