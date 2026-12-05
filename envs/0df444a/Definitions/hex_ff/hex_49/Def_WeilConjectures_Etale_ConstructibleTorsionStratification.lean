-- Prove2me | Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
-- name    : WeilConjectures_Etale_ConstructibleTorsionStratification
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:45:27.671156+00:00
-- url     : https://prove2.me/theorems/ff491da8-c34d-5a99-b84e-b9fb75d06112
-- title:
--   Constructible torsion sheaves from stratifications
-- statement:
--   Let $X$ be a scheme.
--   - A sheaf that is finite locally constant on each stratum of a global constructible stratification of $X$ is constructible torsion (`isConstructibleTorsion_of_stratification`).
--   - A finite locally constant sheaf is constructible torsion; so is the constant sheaf with finite value.
-- source:
--   SGA 4½, Rapport, §2; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_ea.hex_90.Def_FiniteFields_Etale_ConstructibleStalks
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_f8.hex_8f.Def_FiniteFields_Etale_Points
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_e8.hex_c4.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_pullback_stratum
import Definitions.hex_d8.hex_9e.Def_WeilConjectures_Etale_ConstructibleTorsionBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constructible torsion sheaves from stratifications -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

theorem isConstructibleTorsion_of_stratification {X : Scheme.{u}}
    {F : SmallEtaleAbelianSheaf X} (S : ConstructibleEtaleStratification X)
    (hS : ∀ i : S.ι, IsFiniteLocallyConstant ((smallEtalePullback (S.map i)).obj F)) :
    IsConstructibleTorsion F :=
  fun U ↦ ⟨S.pullback U.1.ι, isFiniteLocallyConstant_pullback_stratum U.1.ι S hS⟩

theorem isConstructibleTorsion_of_isFiniteLocallyConstant {X : Scheme.{u}}
    {F : SmallEtaleAbelianSheaf X} (hF : IsFiniteLocallyConstant F) :
    IsConstructibleTorsion F :=
  isConstructibleTorsion_of_stratification (ConstructibleEtaleStratification.single X)
    (fun _ ↦ isFiniteLocallyConstant_pullback (𝟙 X) hF)

theorem isConstructibleTorsion_constant (X : Scheme.{u}) (M : Ab.{u + 1})
    [Finite (ToType M)] :
    IsConstructibleTorsion ((constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj M) :=
  isConstructibleTorsion_of_isFiniteLocallyConstant (isFiniteLocallyConstant_constant X M)

variable {X : Scheme.{u}}

variable (V : X.Opens)

variable [QuasiSeparatedSpace X]

end WeilConjectures.Etale


