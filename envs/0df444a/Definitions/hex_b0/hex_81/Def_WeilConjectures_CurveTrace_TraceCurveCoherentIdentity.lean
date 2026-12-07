-- Prove2me | Definitions.hex_b0.hex_81.Def_WeilConjectures_CurveTrace_TraceCurveCoherentIdentity
-- name    : WeilConjectures_CurveTrace_TraceCurveCoherentIdentity
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:32:23.770359+00:00
-- url     : https://prove2.me/theorems/b081e1db-866b-5728-b401-44c62eea02a3
-- title:
--   Existence of an isomorphism between extension by zero along the identity and the identity functor, compatible with pullback by an automorphism and with composition with open immersions
-- statement:
--   Let $Y$ be a scheme and $\sigma\colon Y\to Y$ an isomorphism such that the square formed by $\sigma$, $\mathrm{id}_Y$, $\mathrm{id}_Y$ and $\sigma$ is cartesian. Sheaves are abelian sheaves on small étale sites; `Etale.shriek` is extension by zero, `shriekCartesianIso` is the isomorphism exchanging extension by zero and pullback attached to a cartesian square, and `Etale.shriekCompIso` is the isomorphism for a composite.
--
--   The file contains one theorem.
--
--   - `Trace.Curve.exists_shriek_identity_coherent`: there is an isomorphism $e$ between the functor of extension by zero along $\mathrm{id}_Y$ and the identity functor of sheaves on $Y$ such that: for every sheaf $A$, $\sigma^*(e_A)$ equals the component at $A$ of `shriekCartesianIso` of the square followed by $e_{\sigma^*A}$; and for every open immersion $j\colon U\to Y$, the isomorphism `shriekCompIso j (𝟙 Y)` followed by $j_!$ applied to $e$ equals the morphism from extension by zero along the composite of $j$ with $\mathrm{id}_Y$ to extension by zero along $j$ induced by the equality of these two morphisms of schemes.
--
--   **Formalization Note.** Schemes are in universe $0$. The last morphism is an `eqToHom`; the composite is written `j ≫ 𝟙 Y`. The theorem asserts existence only; no isomorphism is named.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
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
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Group.Abelian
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
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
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
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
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
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_ca.hex_6f.Def_WeilConjectures_CurveTrace_TraceConjugateHeavy
import Definitions.hex_c2.hex_67.Def_WeilConjectures_CurveTrace_TraceCurveCompositionMates
import Definitions.hex_55.hex_42.Def_WeilConjectures_CurveTrace_TraceCurveIdentityMates
import Definitions.hex_97.hex_00.Def_WeilConjectures_CurveTrace_TraceCurveIdentityShriek
import Definitions.hex_f5.hex_1d.Def_WeilConjectures_CurveTrace_TraceCurveIdentitySites
import Definitions.hex_a6.hex_a4.Def_WeilConjectures_CurveTrace_TracePullbackCohComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

open WeilConjectures.CurveTrace.ParallelComponents.Pasting

namespace WeilConjectures.CurveTrace.Trace.Curve

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.exists_shriek_identity_coherent (Y : Scheme.{0}) (σ : Y ⟶ Y)
    [IsIso σ] (H : IsPullback σ (𝟙 Y) (𝟙 Y) σ) :
    ∃ e : WeilConjectures.Etale.shriek (𝟙 Y) ≅ 𝟭 (FiniteFields.Etale.SmallEtaleAbelianSheaf Y),
      (∀ A : FiniteFields.Etale.SmallEtaleAbelianSheaf Y,
        (FiniteFields.Etale.smallEtalePullback σ).map (e.hom.app A) =
          (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso (𝟙 Y) σ σ (𝟙 Y) H).hom.app A ≫
            e.hom.app ((FiniteFields.Etale.smallEtalePullback σ).obj A)) ∧
      (∀ {U : Scheme.{0}} (j : U ⟶ Y) [IsOpenImmersion j],
        (WeilConjectures.Etale.shriekCompIso j (𝟙 Y)).hom ≫ Functor.whiskerLeft (WeilConjectures.Etale.shriek j) e.hom =
          (eqToHom (by simp only [Category.comp_id]) :
            WeilConjectures.Etale.shriek (j ≫ 𝟙 Y) ⟶ WeilConjectures.Etale.shriek j)) := by
  obtain ⟨r, hrBC, hrComp⟩ := WeilConjectures.CurveTrace.Trace.Curve.exists_restr_identity_coherent Y σ H
  let e : WeilConjectures.Etale.shriek (𝟙 Y) ≅ 𝟭 (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :=
    (WeilConjectures.Etale.shriekAdj (𝟙 Y)).leftAdjointUniq (Adjunction.id.ofNatIsoRight r.symm)
  have he : conjugateEquiv Adjunction.id (WeilConjectures.Etale.shriekAdj (𝟙 Y)) e.hom = r.inv :=
    WeilConjectures.TraceFormula.Glue.conj_leftAdjointUniq_ofNatIsoRight
      (WeilConjectures.Etale.shriekAdj (𝟙 Y)) Adjunction.id r.symm
  have hBC := WeilConjectures.CurveTrace.Trace.Curve.identity_baseChange_of_right_square (WeilConjectures.Etale.shriekAdj (𝟙 Y))
    (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction σ) e r
    (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso (𝟙 Y) σ σ (𝟙 Y) H)
    (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso (𝟙 Y) σ σ (𝟙 Y) H) he
    (WeilConjectures.CurveTrace.PullbackCoh.conj_shriekCartesianIso (𝟙 Y) σ σ (𝟙 Y) H) hrBC
  refine ⟨e, ?_, ?_⟩
  · intro A
    simpa only [Functor.whiskerRight_app, Functor.whiskerLeft_app,
      NatTrans.comp_app] using NatTrans.congr_app hBC A
  · intro U j hj
    let q : WeilConjectures.Etale.shriek (j ≫ 𝟙 Y) ≅ WeilConjectures.Etale.shriek j :=
      eqToIso (by simp only [Category.comp_id])
    let nq : WeilConjectures.Etale.restr j ≅ WeilConjectures.Etale.restr (j ≫ 𝟙 Y) :=
      eqToIso (by simp only [Category.comp_id])
    have hb : conjugateEquiv ((WeilConjectures.Etale.shriekAdj j).comp (WeilConjectures.Etale.shriekAdj (𝟙 Y)))
        (WeilConjectures.Etale.shriekAdj (j ≫ 𝟙 Y)) (WeilConjectures.Etale.shriekCompIso j (𝟙 Y)).hom =
        (WeilConjectures.Etale.restrCompIso j (𝟙 Y)).inv := by
      unfold WeilConjectures.Etale.shriekCompIso
      exact (WeilConjectures.TraceFormula.Glue.conj_leftAdjointUniq_ofNatIsoRight _ _ _).trans
        (Iso.symm_hom _)
    have hq : conjugateEquiv (WeilConjectures.Etale.shriekAdj j) (WeilConjectures.Etale.shriekAdj (j ≫ 𝟙 Y)) q.hom = nq.hom := by
      simpa only [q, nq, eqToIso.hom] using
        (WeilConjectures.CurveTrace.Trace.Curve.conjugate_shriek_eq (j ≫ 𝟙 Y) j (Category.comp_id j))
    have hr : (WeilConjectures.Etale.restrCompIso j (𝟙 Y)).hom ≫ Functor.whiskerRight r.hom (WeilConjectures.Etale.restr j) =
        nq.inv := by
      simpa only [nq, eqToIso.inv] using hrComp j
    have h := WeilConjectures.CurveTrace.Trace.Curve.composition_identity_of_right_square (WeilConjectures.Etale.shriekAdj (𝟙 Y))
      (WeilConjectures.Etale.shriekAdj j) (WeilConjectures.Etale.shriekAdj (j ≫ 𝟙 Y)) e r
      (WeilConjectures.Etale.shriekCompIso j (𝟙 Y)) (WeilConjectures.Etale.restrCompIso j (𝟙 Y)).symm q nq he
      (by simpa only [Iso.symm_hom] using hb) hq
      (by simpa only [Iso.symm_inv] using hr)
    simpa only [q, eqToIso.hom] using h

end WeilConjectures.CurveTrace.Trace.Curve

end


