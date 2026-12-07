-- Prove2me | Definitions.hex_d6.hex_5b.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitEpi
-- name    : WeilConjectures_CurveTrace_PerfectGroupScalarUnitEpi
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T10:30:43.440597+00:00
-- url     : https://prove2.me/theorems/d65b3e4f-455c-5452-b5ba-bef9c9b5663b
-- title:
--   For $m\mid n$, the map from a $(\mathbb Z/n)[G]$-module, or a complex of such modules, to its extension of scalars to $(\mathbb Z/m)[G]$ is an epimorphism on underlying abelian groups
-- statement:
--   Let $m$ divide $n$ and $G$ be a monoid. `GroupScalarChange.extendScalars` is extension of scalars from $(\mathbb Z/n)[G]$-modules to $(\mathbb Z/m)[G]$-modules along the reduction, and `groupScalarUnitNat h G` is the natural transformation from a $(\mathbb Z/n)[G]$-module to its extension of scalars, on underlying abelian groups; for a complex $K$ of $(\mathbb Z/n)[G]$-modules, `groupScalarComplexUnit h G K` is the corresponding morphism of complexes of abelian groups.
--
--   - `GroupScalarChange.groupScalarUnitNat_epi`: for every $(\mathbb Z/n)[G]$-module $N$, the component of `groupScalarUnitNat h G` at $N$ is an epimorphism of abelian groups. Registered as an instance.
--   - `GroupScalarChange.groupScalarComplexUnit_epi`: for every complex $K$ of $(\mathbb Z/n)[G]$-modules of an arbitrary shape, `groupScalarComplexUnit h G K` is an epimorphism of complexes of abelian groups. Registered as an instance.
--
--   **Formalization Note.** $G$ is in `Type`, modules in universe $1$; $G$ is only a monoid.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Module.ZMod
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
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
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
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.QuotSMulTop
import Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
import Definitions.hex_a0.hex_48.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplex
import Definitions.hex_0a.hex_95.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplexCokernel
import Definitions.hex_2a.hex_14.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnderlying
import Definitions.hex_02.hex_2f.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitNaturality
import Definitions.hex_e2.hex_fb.Def_WeilConjectures_CurveTrace_PerfectZModScalarCokernel
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.GroupScalarChange

set_option backward.isDefEq.respectTransparency false

variable {m n : ℕ} (h : m ∣ n) (G : Type) [Monoid G]

instance _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat_epi (N : ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) :
    Epi ((WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat h G).app N) := by
  change Epi ((WeilConjectures.CurveTrace.GroupScalarChange.moduleUnderlyingIso (ZMod n) G).hom.app N ≫
    WeilConjectures.CurveTrace.zmodScalarExtensionUnit h ((WeilConjectures.CurveTrace.GroupScalarChange.coefficientModuleFunctor (ZMod n) G).obj N) ≫
      (WeilConjectures.CurveTrace.GroupScalarChange.extendUnderlyingIso (ZMod n) G (ZMod m) (ZMod.castHom h (ZMod m))).inv.app N)
  infer_instance

instance _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexUnit_epi {I : Type*} {c : ComplexShape I}
    (K : HomologicalComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) c) :
    Epi (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexUnit h G K) := by
  rw [← WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexCokernelIso_projection]
  infer_instance

end WeilConjectures.CurveTrace.GroupScalarChange

end


