-- Prove2me | Definitions.hex_63.hex_f5.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartFlatOperations
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartFlatOperations
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:28.277897+00:00
-- url     : https://prove2.me/theorems/63f5bd90-2dfb-5f78-ada4-c16a3249c1a8
-- title:
--   Sheaves of $\mathbb Z/n$-modules: flatness of stalks is stable under isomorphism, zero objects and binary direct sums; constructibility under zero objects and binary direct sums
-- statement:
--   Let $X$ be a scheme and $n$ a natural number. `Sheaves X n` is the abelian category of sheaves of $\mathbb Z/n$-modules on the small étale site of $X$; complexes are cochain complexes in it indexed by $\mathbb Z$, and $Q$ is the localization functor to the derived category. For an étale $X$-scheme $U$, the generator of $U$ is the free sheaf of $\mathbb Z/n$-modules on $U$ (`coefficientGenerator U n`). A sheaf has flat stalks if the stalks of its underlying abelian sheaf at geometric points are flat $\mathbb Z/n$-modules, and is constructible if its underlying abelian sheaf is constructible torsion.
--
--   - `flatProduct`: the product of two flat $\mathbb Z/n$-modules is flat.
--   - `coefficientFlatStalks_of_iso`: a sheaf isomorphic to a sheaf with flat stalks has flat stalks.
--   - `coefficientFlatStalks_of_isZero`: a zero sheaf has flat stalks.
--   - `coefficientFlatStalks_biprod`: the direct sum of two sheaves with flat stalks has flat stalks.
--   - `coefficientConstructible_of_isZero`: a zero sheaf is constructible.
--   - `coefficientConstructible_biprod`: the direct sum of two constructible sheaves is constructible. All declarations are in the namespace `ResolutionChart`.
--
--   **Formalization Note.** Schemes are in universe $0$. Four local instances provide binary biproducts and their preservation by the forgetful and fibre functors. Constructibility under isomorphism is not stated here. The file also declares the local instances `flatOpsBinaryBiproducts`, `perfectParallelResolutionChartFlatOperationsAdditive`, `flatOpsForgetBinary`, `flatOpsPointBinary`, not named above.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.AB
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
import Mathlib.CategoryTheory.Abelian.Transfer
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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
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
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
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
import Mathlib.RingTheory.Flat.Basic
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
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_48.hex_d8.Def_WeilConjectures_CurveTrace_PerfectFlatStalks
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules
import Definitions.hex_d8.hex_9e.Def_WeilConjectures_Etale_ConstructibleTorsionBasic
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.flatStalks_fibre_additive

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

open scoped ZeroObject

namespace WeilConjectures.CurveTrace.ResolutionChart

open CoefficientComplex.Coefficients

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {n : ℕ}

local instance _root_.WeilConjectures.CurveTrace.ResolutionChart.flatOpsBinaryBiproducts : HasBinaryBiproducts (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) := Abelian.hasBinaryBiproducts

local instance _root_.WeilConjectures.CurveTrace.ResolutionChart.perfectParallelResolutionChartFlatOperationsAdditive (Φ : GrothendieckTopology.Point.{0} (FiniteFields.Etale.smallEtaleSiteTopology X)) :
    (Φ.sheafFiber (A := Ab.{1})).Additive := Functor.additive_of_preserves_binary_products _

local instance _root_.WeilConjectures.CurveTrace.ResolutionChart.flatOpsForgetBinary : PreservesBinaryBiproducts (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

local instance _root_.WeilConjectures.CurveTrace.ResolutionChart.flatOpsPointBinary
    (Φ : GrothendieckTopology.Point.{0} (FiniteFields.Etale.smallEtaleSiteTopology X)) :
    PreservesBinaryBiproducts (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n ⋙ (Φ.sheafFiber (A := Ab.{1}))) :=
  preservesBinaryBiproducts_of_preservesBiproducts _


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.flatProduct {M N : Type 1} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod n) M] [Module (ZMod n) N]
    [Module.Flat (ZMod n) M] [Module.Flat (ZMod n) N] : Module.Flat (ZMod n) (M × N) := by
  let A : Fin 2 → ModuleCat.{1} (ZMod n) := ![ModuleCat.of (ZMod n) M, ModuleCat.of (ZMod n) N]
  letI (i : Fin 2) : Module.Flat (ZMod n) (A i) := by
    fin_cases i <;> dsimp [A] <;> infer_instance
  letI : Module.Flat (ZMod n) (∀ i, A i) :=
    Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := ZMod n)).symm
  exact Module.Flat.of_linearEquiv (LinearEquiv.piFinTwo (ZMod n) (fun i => A i)).symm

variable {F G : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n}


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientFlatStalks_of_iso (e : F ≅ G)
    (hG : WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj G) n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n G)) :
    WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj F) n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n F) := by
  intro Ω _ _ s
  let Φ := Scheme.pointSmallEtale s
  let B : Ab.{1} := Φ.sheafFiber.obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj F)
  let D : Ab.{1} := Φ.sheafFiber.obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj G)
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled Φ.sheafFiber n _ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n F))
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n D
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled Φ.sheafFiber n _ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n G))
  letI : Module.Flat (ZMod n) D := hG Ω s
  let a : B ≃+ D := (Φ.sheafFiber.mapIso ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapIso e)).addCommGroupIsoToAddEquiv
  let l : B ≃ₗ[ZMod n] D := { toAddEquiv := a, map_smul' := ZMod.map_smul a.toAddMonoidHom }
  exact Module.Flat.of_linearEquiv l


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientFlatStalks_of_isZero (hF : IsZero F) :
    WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj F) n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n F) := by
  intro Ω _ _ s
  let Φ := Scheme.pointSmallEtale s
  let B : Ab.{1} := Φ.sheafFiber.obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj F)
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled Φ.sheafFiber n _ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n F))
  letI : Subsingleton B := (AddCommGrpCat.isZero_iff_subsingleton).mp
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n ⋙ Φ.sheafFiber).map_isZero hF)
  infer_instance


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientFlatStalks_biprod
    (hF : WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj F) n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n F))
    (hG : WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj G) n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n G)) :
    WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (F ⊞ G)) n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n (F ⊞ G)) := by
  intro Ω _ _ s
  let Φ := Scheme.pointSmallEtale s
  let A : Ab.{1} := Φ.sheafFiber.obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj F)
  let D : Ab.{1} := Φ.sheafFiber.obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj G)
  let B : Ab.{1} := Φ.sheafFiber.obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (F ⊞ G))
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n A
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled Φ.sheafFiber n _ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n F))
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n D
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled Φ.sheafFiber n _ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n G))
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled Φ.sheafFiber n _ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n (F ⊞ G)))
  letI : Module.Flat (ZMod n) A := hF Ω s
  letI : Module.Flat (ZMod n) D := hG Ω s
  letI : Module.Flat (ZMod n) (A × D) := WeilConjectures.CurveTrace.ResolutionChart.flatProduct
  let e : B ≅ AddCommGrpCat.of (A × D) :=
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n ⋙ Φ.sheafFiber).mapBiprod F G ≪≫ AddCommGrpCat.biprodIsoProd A D
  let a : B ≃+ (A × D) := e.addCommGroupIsoToAddEquiv
  let l : B ≃ₗ[ZMod n] (A × D) := { toAddEquiv := a, map_smul' := ZMod.map_smul a.toAddMonoidHom }
  exact Module.Flat.of_linearEquiv l

theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientConstructible_of_isZero (hF : IsZero F) :
    FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj F) := by
  let e : (0 : FiniteFields.Etale.SmallEtaleAbelianSheaf X) ≅ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj F :=
    (isZero_zero _).iso ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map_isZero hF)
  exact (FiniteFields.Etale.isConstructibleTorsion_iso e).mp (FiniteFields.Etale.isConstructibleTorsion_zero X)

theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientConstructible_biprod
    (hF : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj F))
    (hG : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj G)) :
    FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (F ⊞ G)) :=
  (FiniteFields.Etale.isConstructibleTorsion_iso ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapBiprod F G)).mpr
    (WeilConjectures.Etale.isConstructibleTorsion_biprod hF hG)

end WeilConjectures.CurveTrace.ResolutionChart

end


