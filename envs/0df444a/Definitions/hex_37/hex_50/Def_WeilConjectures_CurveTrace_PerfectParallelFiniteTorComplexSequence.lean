-- Prove2me | Definitions.hex_37.hex_50.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexSequence
-- name    : WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexSequence
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:52:03.087623+00:00
-- url     : https://prove2.me/theorems/37501fdf-164e-5661-8058-22d63280aa65
-- title:
--   The functor of total Godement sections on complexes of sheaves killed by $n$ is additive and sends short exact sequences to short exact sequences of complexes of $\mathbb Z/n$-modules
-- statement:
--   Let $X$ be a scheme and $n$ a natural number. `CoefficientComplex.Category X n` is the category of complexes (indexed by $\mathbb Z$) of abelian sheaves on the small étale site of $X$ killed by $n$, a full subcategory of complexes of abelian sheaves; `totalFunctor X n` sends such a complex to the total complex of $\mathbb Z/n$-modules of global sections of its Godement resolutions, and `abelianTotalFunctor X` is the same construction with values in complexes of abelian groups.
--
--   - `CoefficientComplex.totalFunctor_additive`: `totalFunctor X n` is additive. Registered as an instance.
--   - `CoefficientComplex.totalShortComplex`: the image of a short complex $S$ of `Category X n` under `totalFunctor` (an abbreviation).
--   - `CoefficientComplex.totalForgetShortComplexIso`: the isomorphism between the short complex of complexes of abelian groups underlying `totalShortComplex S` and the image under `abelianTotalFunctor` of the short complex of complexes of abelian sheaves underlying $S$, obtained from `totalFunctorForgetIso`.
--   - `CoefficientComplex.totalFunctor_shortExact`: if the short complex of complexes of abelian sheaves underlying $S$ is short exact, then `totalShortComplex S` is short exact.
--
--   **Formalization Note.** $X$ is in universe $0$, modules in universe $1$. After the instance, the file makes `totalFunctor`, `abelianTotalFunctor` and `lambdaTotal` locally irreducible.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
import Definitions.hex_41.hex_61.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExact
import Definitions.hex_07.hex_7c.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFunctorForget
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace.CoefficientComplex

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000

variable (X : Scheme.{0}) (n : ℕ)

instance _root_.WeilConjectures.CurveTrace.CoefficientComplex.totalFunctor_additive : (WeilConjectures.CurveTrace.CoefficientComplex.totalFunctor X n).Additive where
  map_add {K L} f g := by
    let V := (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)
    apply V.map_injective
    change V.map (WeilConjectures.CurveTrace.CoefficientComplex.totalMap X n (f + g)) = V.map (WeilConjectures.CurveTrace.CoefficientComplex.totalMap X n f + WeilConjectures.CurveTrace.CoefficientComplex.totalMap X n g)
    rw [V.map_add, WeilConjectures.CurveTrace.CoefficientComplex.totalMap_forget, WeilConjectures.CurveTrace.CoefficientComplex.totalMap_forget, WeilConjectures.CurveTrace.CoefficientComplex.totalMap_forget]
    change (WeilConjectures.CurveTrace.CoefficientComplex.forgetTotalIso X n K).hom ≫ (WeilConjectures.CurveTrace.CoefficientComplex.abelianTotalFunctor X).map (f.hom + g.hom) ≫
      (WeilConjectures.CurveTrace.CoefficientComplex.forgetTotalIso X n L).inv = _
    rw [(WeilConjectures.CurveTrace.CoefficientComplex.abelianTotalFunctor X).map_add]
    simp only [Preadditive.add_comp, Preadditive.comp_add]

set_option backward.isDefEq.respectTransparency true

attribute [local irreducible] WeilConjectures.CurveTrace.CoefficientComplex.totalFunctor WeilConjectures.CurveTrace.CoefficientComplex.abelianTotalFunctor WeilConjectures.CurveTrace.CoefficientComplex.lambdaTotal


abbrev _root_.WeilConjectures.CurveTrace.CoefficientComplex.totalShortComplex (S : ShortComplex (WeilConjectures.CurveTrace.CoefficientComplex.Category X n)) := S.map (WeilConjectures.CurveTrace.CoefficientComplex.totalFunctor X n)


def _root_.WeilConjectures.CurveTrace.CoefficientComplex.totalForgetShortComplexIso (S : ShortComplex (WeilConjectures.CurveTrace.CoefficientComplex.Category X n)) :
    (WeilConjectures.CurveTrace.CoefficientComplex.totalShortComplex X n S).map
      ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)) ≅
    (S.map (WeilConjectures.CurveTrace.CoefficientComplex.killedProperty X n).ι).map (WeilConjectures.CurveTrace.CoefficientComplex.abelianTotalFunctor X) := by
  rw [← ShortComplex.map_comp, ← ShortComplex.map_comp]
  exact S.mapNatIso (WeilConjectures.CurveTrace.CoefficientComplex.totalFunctorForgetIso X n)


theorem _root_.WeilConjectures.CurveTrace.CoefficientComplex.totalFunctor_shortExact (S : ShortComplex (WeilConjectures.CurveTrace.CoefficientComplex.Category X n))
    (hS : (S.map (WeilConjectures.CurveTrace.CoefficientComplex.killedProperty X n).ι).ShortExact) :
    (WeilConjectures.CurveTrace.CoefficientComplex.totalShortComplex X n S).ShortExact := by
  let V := (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)
  apply ShortExact.reflects_shortExact_of_faithful V
  exact ShortComplex.shortExact_of_iso (WeilConjectures.CurveTrace.CoefficientComplex.totalForgetShortComplexIso X n S).symm
    (WeilConjectures.CurveTrace.CoefficientComplex.abelianTotal_shortExact X (S.map (WeilConjectures.CurveTrace.CoefficientComplex.killedProperty X n).ι) hS)

end WeilConjectures.CurveTrace.CoefficientComplex

end


