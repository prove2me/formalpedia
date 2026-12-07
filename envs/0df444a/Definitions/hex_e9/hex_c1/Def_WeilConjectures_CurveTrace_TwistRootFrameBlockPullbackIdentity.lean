-- Prove2me | Definitions.hex_e9.hex_c1.Def_WeilConjectures_CurveTrace_TwistRootFrameBlockPullbackIdentity
-- name    : WeilConjectures_CurveTrace_TwistRootFrameBlockPullbackIdentity
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T14:55:32.307771+00:00
-- url     : https://prove2.me/theorems/e9c10f73-ecff-525e-ad29-db2f1475ec24
-- title:
--   Pullback along the identity on derived global sections of étale sheaves is the identity, computed through Godement resolutions
-- statement:
--   Let $Y$ be a scheme and $F$ an abelian sheaf on its small étale site; `Godement.pullbackCoefficientOnDerived u A θ` is the morphism on derived global sections given by pullback along an isomorphism $u$ followed by the map induced by $\theta\colon u^*A\to H$.
--
--   - `Godement.idResolutionMap`: for a complex $K$ of sheaves on $Y$, the morphism $(\mathrm{id}_Y)^*K\to K$ given termwise by the isomorphism $(\mathrm{id}_Y)^*\cong\mathrm{Id}$ (an abbreviation).
--   - `Godement.constIso_id_eq`: for an abelian group $B$, the isomorphism `Etale.constIso` for $\mathrm{id}_Y$ is the component at the constant sheaf of $(\mathrm{id}_Y)^*\cong\mathrm{Id}$.
--   - `Godement.sectionsPullback_id_app`: pullback of sections along $\mathrm{id}_Y$ followed by the map on sections induced by $(\mathrm{id}_Y)^*G\cong G$ is the identity.
--   - `Godement.idResolutionMap_augmentation`: `idResolutionMap` of the Godement resolution of $F$ is compatible with the augmentations and with $(\mathrm{id}_Y)^*F\cong F$.
--   - `Godement.pullbackCoefficientOnDerived_id`: `pullbackCoefficientOnDerived` for $\mathrm{id}_Y$ and $(\mathrm{id}_Y)^*F\cong F$ is the identity.
--   - `Godement.pullbackCoefficientOnDerived_id_comp`: for $T\colon F\to H$, `pullbackCoefficientOnDerived` for $\mathrm{id}_Y$ and the composite of $(\mathrm{id}_Y)^*F\cong F$ with $T$ is $R\Gamma(Y,T)$.
--   - `Godement.idNormalizedPlusSectionsUnit`: a local instance: the unit of the right derived functor of global sections is invertible at a Godement resolution.
--
--   **Formalization Note.** Schemes are in universe $0$. The suffix `Identity` records that this bundle is one part of a file cut into several bundles; the name is broader than the content.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.CategoryTheory.Shift.ShiftedHom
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
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Kaehler.Basic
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
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_28.hex_33.Def_WeilConjectures_CurveTrace_MapComplexCompRefl
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_cb.hex_ec.Def_WeilConjectures_CurveTrace_PerfectComponentsCompactCohomology
import Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
import Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
import Definitions.hex_93.hex_2e.Def_WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves
import Definitions.hex_b5.hex_dc.Def_WeilConjectures_CurveTrace_PerfectComponentsNativeCoproduct
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_1f.hex_a9.Def_WeilConjectures_CurveTrace_PerfectGodementNativePullback
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_1a.hex_b1.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
import Definitions.hex_a9.hex_af.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficientComposition
import Definitions.hex_a9.hex_28.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficientNaturality
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_81.hex_b5.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsFrameNativeCoproduct
import Definitions.hex_0b.hex_34.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullback
import Definitions.hex_4f.hex_60.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullbackComplement4
import Definitions.hex_a2.hex_5e.Def_WeilConjectures_CurveTrace_TwistRootFrameBlockSupport
import Definitions.hex_f7.hex_76.Def_WeilConjectures_CurveTrace_TwistRootFrameCoefficientDeck
import Definitions.hex_aa.hex_f4.Def_WeilConjectures_CurveTrace_TwistRootFrameCoefficientFrobenius
import Definitions.hex_55.hex_33.Def_WeilConjectures_CurveTrace_TwistRootFrameNativeBlocks
import Definitions.hex_95.hex_56.Def_WeilConjectures_CurveTrace_TwistRootFrameNativeOperatorWeighted
import Definitions.hex_5e.hex_96.Def_WeilConjectures_CurveTrace_TwistRootPullbackCompositionComplement4
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Coproduct.isNoetherianFrameTotalFrameNativeCoproduct
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Coproduct.perfectParallelComponentsCompactCohomologyIsNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.blockSuppFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.nativeOpFrameNoetherian

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

local instance _root_.WeilConjectures.CurveTrace.Godement.idNormalizedPlusSectionsUnit {Z : Scheme.{0}} (B : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) :
    IsIso ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Z)).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient (FiniteFields.Etale.SmallEtaleAbelianSheaf Z)).obj (WeilConjectures.CurveTrace.Godement.Normalized.plus Z B))) :=
  CategoryTheory.Abelian.isIso_rightDerivedFunctorPlusUnit_preadditiveCoyoneda (WeilConjectures.CurveTrace.Godement.integralSheaf Z) (WeilConjectures.CurveTrace.Godement.Normalized.plus Z B) 0
    (WeilConjectures.CurveTrace.Godement.Normalized.extended_acyclic Z B)

variable {Y : Scheme.{0}} (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y)


abbrev _root_.WeilConjectures.CurveTrace.Godement.idResolutionMap (K : CochainComplex (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) ℤ) :
    ((FiniteFields.Etale.smallEtalePullback (𝟙 Y)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ K :=
  (NatTrans.mapHomologicalComplex (FiniteFields.Etale.smallEtalePullbackId Y).hom (ComplexShape.up ℤ)).app K ≫
    (Functor.mapHomologicalComplexIdIso (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) (ComplexShape.up ℤ)).hom.app K

theorem _root_.WeilConjectures.CurveTrace.Godement.constIso_id_eq (B : Ab.{1}) : WeilConjectures.Etale.constIso (𝟙 Y) B = (FiniteFields.Etale.smallEtalePullbackId Y).app (WeilConjectures.Etale.const Y B) := by
  ext1
  rw [WeilConjectures.Etale.constIso, FiniteFields.Etale.smallEtalePullbackConstantIso_id]
  simp


theorem _root_.WeilConjectures.CurveTrace.Godement.sectionsPullback_id_app (G : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :
    (WeilConjectures.CurveTrace.Godement.sectionsPullback (𝟙 Y)).app G ≫
      (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)).map ((FiniteFields.Etale.smallEtalePullbackId Y).hom.app G) = 𝟙 _ := by
  ext x
  change (WeilConjectures.Etale.constIso (𝟙 Y) (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫ (FiniteFields.Etale.smallEtalePullback (𝟙 Y)).map x ≫
      (FiniteFields.Etale.smallEtalePullbackId Y).hom.app G = x
  rw [(FiniteFields.Etale.smallEtalePullbackId Y).hom.naturality x, WeilConjectures.CurveTrace.Godement.constIso_id_eq]
  simp

theorem _root_.WeilConjectures.CurveTrace.Godement.idResolutionMap_augmentation :
    (singleMapHomologicalComplex (FiniteFields.Etale.smallEtalePullback (𝟙 Y)) (ComplexShape.up ℤ) 0).inv.app F ≫
        ((FiniteFields.Etale.smallEtalePullback (𝟙 Y)).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (WeilConjectures.CurveTrace.Godement.Normalized.augmentationPlus Y F).hom ≫ WeilConjectures.CurveTrace.Godement.idResolutionMap (WeilConjectures.CurveTrace.Godement.Normalized.plus Y F).obj =
      (WeilConjectures.CurveTrace.Godement.Normalized.singleCoefficientMap Y ((FiniteFields.Etale.smallEtalePullbackId Y).hom.app F)).hom ≫
        (WeilConjectures.CurveTrace.Godement.Normalized.augmentationPlus Y F).hom := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, WeilConjectures.CurveTrace.Godement.idResolutionMap, NatTrans.mapHomologicalComplex_app_f,
    Functor.mapHomologicalComplex_map_f]
  have e : ((Functor.mapHomologicalComplexIdIso (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) (ComplexShape.up ℤ)).hom.app
      (WeilConjectures.CurveTrace.Godement.Normalized.extended Y F)).f 0 = 𝟙 _ := rfl
  have nat := (FiniteFields.Etale.smallEtalePullbackId Y).hom.naturality ((WeilConjectures.CurveTrace.Godement.Normalized.augmentationPlus Y F).hom.f 0)
  rw [e, Category.comp_id, nat, ← Category.assoc]
  congr 1


theorem _root_.WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_id :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived (𝟙 Y) F
      ((FiniteFields.Etale.smallEtalePullbackId Y).hom.app F)) = 𝟙 _ := by
  have hc := WeilConjectures.CurveTrace.Godement.pullbackCoefficient_via_resolution (𝟙 Y) ((FiniteFields.Etale.smallEtalePullbackId Y).hom.app F)
    (WeilConjectures.CurveTrace.Godement.Normalized.plus Y F) (WeilConjectures.CurveTrace.Godement.Normalized.augmentationPlus Y F) (WeilConjectures.CurveTrace.Godement.Normalized.plus Y F)
    (WeilConjectures.CurveTrace.Godement.Normalized.augmentationPlus Y F) (WeilConjectures.CurveTrace.Godement.idResolutionMap (WeilConjectures.CurveTrace.Godement.Normalized.plus Y F).obj)
    (WeilConjectures.CurveTrace.Godement.idResolutionMap_augmentation F)
  have hs : (NatTrans.mapHomologicalComplex (WeilConjectures.CurveTrace.Godement.sectionsPullback (𝟙 Y)) (ComplexShape.up ℤ)).app
        (WeilConjectures.CurveTrace.Godement.Normalized.plus Y F).obj ≫
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (WeilConjectures.CurveTrace.Godement.pulledSectionsFunctor (𝟙 Y)))
        (ComplexShape.up ℤ)).app (WeilConjectures.CurveTrace.Godement.Normalized.plus Y F).obj).inv ≫
      ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (WeilConjectures.CurveTrace.Godement.idResolutionMap (WeilConjectures.CurveTrace.Godement.Normalized.plus Y F).obj) = 𝟙 _ := by
    apply HomologicalComplex.hom_ext _ _ (fun q => ?_)
    erw [WeilConjectures.CurveTrace.mapComplexComp_refl_inv]
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      Functor.mapHomologicalComplex_map_f, HomologicalComplex.id_f]
    erw [Category.id_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      Category.comp_id]
    exact WeilConjectures.CurveTrace.Godement.sectionsPullback_id_app _
  rw [hs, CategoryTheory.Functor.map_id, Category.comp_id] at hc
  exact (cancel_mono (WeilConjectures.CurveTrace.Godement.viaQ (WeilConjectures.CurveTrace.Godement.Normalized.plus Y F) (WeilConjectures.CurveTrace.Godement.Normalized.augmentationPlus Y F)).hom).1
    (hc.trans (Category.id_comp _).symm)


theorem _root_.WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_id_comp {H : FiniteFields.Etale.SmallEtaleAbelianSheaf Y} (T : F ⟶ H) :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived (𝟙 Y) F
      ((FiniteFields.Etale.smallEtalePullbackId Y).hom.app F ≫ T)) =
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.map
      (DerivedCategory.Plus.Q.map (WeilConjectures.CurveTrace.Godement.Normalized.singleCoefficientMap Y T))) := by
  rw [← WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_comp, CategoryTheory.Functor.map_comp,
    WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_id, Category.id_comp]

end WeilConjectures.CurveTrace.Godement

end


