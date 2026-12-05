-- Prove2me | Definitions.hex_13.hex_e8.Def_WeilConjectures_CurveTrace_PerfectGeometricCoefficientDescent
-- name    : WeilConjectures_CurveTrace_PerfectGeometricCoefficientDescent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:14:54.715507+00:00
-- url     : https://prove2.me/theorems/13e8112f-3bd7-5240-b8d0-4b7e65fd855a
-- title:
--   Geometric Frobenius on the pullback to the algebraic closure
-- statement:
--   Let $X$ be a scheme over a finite field $k$ and $\bar X=X\times_k\bar k$. The automorphism $\tau$ of $\bar X$ induced by Frobenius of $\bar k$ commutes with the projection $\bar X\to X$, and so does its inverse; hence pulling back étale sheaves along the projection and then along $\tau^{-1}$ is isomorphic to pulling back along the projection (`descendedFrobeniusIso`).
-- source:
--   SGA 4½, Rapport, §1.2 (Frobenius on $\bar X$); formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_09.hex_cf.Def_FiniteFields_FiniteField_ExtensionComplement
import Definitions.hex_38.hex_15.Def_FiniteFields_FiniteField_Frobenius
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius
import Definitions.hex_8a.hex_50.Def_FiniteFields_Schemes_GeneralFrobeniusNaturality
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_36.hex_86.Def_WeilConjectures_Etale_ExtNatIso
import Definitions.hex_14.hex_1c.Def_WeilConjectures_Etale_FrobeniusTrivialCohomology
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
import Definitions.hex_c1.hex_c0.Def_WeilConjectures_Etale_RelativeFrobeniusEtale
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometric Frobenius on the pullback to the algebraic closure -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))

theorem tau_comp_projection : tauSigma p c ≫ pullback.fst c (toBase k) =
    pullback.fst c (toBase k) := by
  simp only [tauSigma, pullback.lift_fst, Category.comp_id]

theorem inverseTau_comp_projection : inv (tauSigma p c) ≫ pullback.fst c (toBase k) =
    pullback.fst c (toBase k) := by
  apply (cancel_epi (tauSigma p c)).1
  rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp, tau_comp_projection]

def descendedFrobeniusIso :
    smallEtalePullback (pullback.fst c (toBase k)) ⋙
        smallEtalePullback (inv (tauSigma p c)) ≅
      smallEtalePullback (pullback.fst c (toBase k)) :=
  (smallEtalePullbackComp (inv (tauSigma p c)) (pullback.fst c (toBase k))).symm ≪≫
    eqToIso (congrArg smallEtalePullback (inverseTau_comp_projection p c))

end WeilConjectures.CurveTrace


