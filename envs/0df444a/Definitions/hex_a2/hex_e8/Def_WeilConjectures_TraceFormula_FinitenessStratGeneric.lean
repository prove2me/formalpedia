-- Prove2me | Definitions.hex_a2.hex_e8.Def_WeilConjectures_TraceFormula_FinitenessStratGeneric
-- name    : WeilConjectures_TraceFormula_FinitenessStratGeneric
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:57:18.012478+00:00
-- url     : https://prove2.me/theorems/a2e83132-15b9-59d0-a58f-e4c5b5d08969
-- title:
--   Finite local constancy of pullbacks along composites
-- statement:
--   For morphisms $f:X\to Y$, $g:Y\to Z$ and an abelian sheaf $F$ on $Z_{\mathrm{et}}$: if $g^*F$ is finite locally constant, so is $(fg)^*F$, and more generally $h^*F$ for any $h$ factoring through $g$; and $(fg)^*F$ is finite locally constant when $f^*g^*F$ is.
-- source:
--   Auxiliary material of this formalization (étale cohomology), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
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
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_b4.hex_a5.Def_WeilConjectures_Etale_ProjLineCharts
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite local constancy of pullbacks along composites -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.ProjLine

universe u

set_option backward.isDefEq.respectTransparency.types false

theorem isFiniteLocallyConstant_pullback_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {F : SmallEtaleAbelianSheaf Z} (h : IsFiniteLocallyConstant ((smallEtalePullback g).obj F)) :
    IsFiniteLocallyConstant ((smallEtalePullback (f ≫ g)).obj F) :=
  (isFiniteLocallyConstant_iso ((smallEtalePullbackComp f g).app F)).mpr
    (isFiniteLocallyConstant_pullback f h)

theorem isFiniteLocallyConstant_pullback_of_fac {X Y Z : Scheme.{u}} {h : X ⟶ Z} (f : X ⟶ Y)
    (g : Y ⟶ Z) (e : f ≫ g = h) {F : SmallEtaleAbelianSheaf Z}
    (hg : IsFiniteLocallyConstant ((smallEtalePullback g).obj F)) :
    IsFiniteLocallyConstant ((smallEtalePullback h).obj F) :=
  e ▸ isFiniteLocallyConstant_pullback_comp f g hg

theorem isFiniteLocallyConstant_pullback_comp_of {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {F : SmallEtaleAbelianSheaf Z}
    (h : IsFiniteLocallyConstant ((smallEtalePullback f).obj ((smallEtalePullback g).obj F))) :
    IsFiniteLocallyConstant ((smallEtalePullback (f ≫ g)).obj F) :=
  (isFiniteLocallyConstant_iso ((smallEtalePullbackComp f g).app F)).mpr h

end WeilConjectures.TraceFormula.Finiteness


