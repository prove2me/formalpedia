-- Prove2me | Definitions.hex_a6.hex_a4.Def_WeilConjectures_CurveTrace_TracePullbackCohComplement
-- name    : WeilConjectures_CurveTrace_TracePullbackCohComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:57:03.05413+00:00
-- url     : https://prove2.me/theorems/a6a44885-a35d-5e78-9b38-ac9ecc5cc65c
-- title:
--   Coherence of the comparison of extensions by zero along nested opens with pullback along a self-map of the ambient scheme
-- statement:
--   Sheaves are abelian sheaves on small étale sites; $j_!$ is extension by zero along an open immersion, $j^{\mathrm r}$ restriction, $f^*$, $f_*$ pullback and pushforward. Consider open immersions $j'\colon U'\to U$, $\iota\colon U'_b\to U_b$, $i_U\colon U_b\to X_b$, morphisms $\pi_U\colon U_b\to U$, $\pi'\colon U'_b\to U'$ forming a cartesian square with $j'$ and $\iota$, a morphism $\sigma\colon X_b\to X_b$, and morphisms $F_U\colon U_b\to U_b$, $F'\colon U'_b\to U'_b$ that are base changes of $\sigma$ and satisfy $F_U\,;\pi_U=\pi_U$, $F'\,;\pi'=\pi'$. The comparison `Φab` is a natural map $i_{U!}\,\pi_U^*\,j'_!\to(\iota\,;i_U)_!\,\pi'^*$, and `cohL`, `cohR` are the two ways of composing it with pullback along $\sigma$, using the base change isomorphisms for $\sigma$ and the isomorphisms $F^*\pi^*\cong\pi^*$ (`descIso`).
--
--   Main statements:
--
--   - `cohL_eq_cohR`: the two composites are equal.
--   - `cohL_eq_cohR_app`: the same equality written at a sheaf $A$ on $U'$.
--
--   Auxiliary statements:
--
--   - `conj_associator_inv`, `conj_shriekCartesianIso`, `conj_shriekCompIso_inv`, `conj_descIso`, `conj_Φab`, `conj_cohL`, `conj_cohR`: the conjugates (mates under the relevant composite adjunctions) of the associator, of the base change isomorphism for extension by zero, of the isomorphism $(j\,;k)_!\cong k_!j_!$, of `descIso`, of `Φab`, and of the two composites, expressed through restriction and pushforward.
--   - `coh_right`: the equality of the two right-adjoint expressions obtained for `cohL` and `cohR`.
--   - `restrCartesianPushforwardIso_inv_app_app`, `restrCompIso_hom_app_app`, `restr_map_app`, `pushforwardComp_inv_restr_app_app`, `eqToHom_restr_app_app`: the sections over an étale object of the natural maps involved, as restriction maps of the sheaf along explicit morphisms of étale schemes.
--   - `hom_ext_into`, `proj_comp`, `bc_proj`, `iso_inv_fst_assoc'`: elementary statements on morphisms of étale schemes and fibre products used to compare those morphisms.
--
--   **Formalization Note.** Schemes are in universe $0$. A local notation abbreviates the pullback–pushforward adjunction. All statements are in the namespace `PullbackCoh`; the definitions of `Φab`, `cohL`, `cohR`, `descIso` are in another bundle. In the compiled signatures, some hypotheses declared as variables in the file are absent: `(hU : FU ≫ πU = πU)` is not a hypothesis of `conj_Φab`, `conj_cohL`; `(h' : F' ≫ π' = π')` is not a hypothesis of `conj_Φab`, `conj_cohR`, `hom_ext_into`.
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
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Definitions.hex_ca.hex_6f.Def_WeilConjectures_CurveTrace_TraceConjugateHeavy
import Definitions.hex_92.hex_c9.Def_WeilConjectures_CurveTrace_TracePullbackCoh
import Definitions.hex_c0.hex_1c.Def_WeilConjectures_CurveTrace_TraceQuarryPastingShriekSite
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.PullbackCoh

open ParallelComponents.Pasting

open WeilConjectures.TraceFormula.Glue (conj_leftAdjointUniq_ofNatIsoRight pullbackComp_conj_inv
  eqToHom_conj)

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

local notation "𝒜" => FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction

section Conj

variable {C D : Type*} [Category C] [Category D]

variable {A B E F₀ : Type*} [Category A] [Category B] [Category E] [Category F₀]

theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.conj_associator_inv {L₀₁ : A ⥤ B} {R₁₀ : B ⥤ A} {L₁₂ : B ⥤ E} {R₂₁ : E ⥤ B}
    {L₂₃ : E ⥤ F₀} {R₃₂ : F₀ ⥤ E} (adj₀₁ : L₀₁ ⊣ R₁₀) (adj₁₂ : L₁₂ ⊣ R₂₁)
    (adj₂₃ : L₂₃ ⊣ R₃₂) :
    conjugateEquiv ((adj₀₁.comp adj₁₂).comp adj₂₃) (adj₀₁.comp (adj₁₂.comp adj₂₃))
      (Functor.associator _ _ _).inv = (Functor.associator _ _ _).inv := by
  rw [← cancel_mono (Functor.associator R₃₂ R₂₁ R₁₀).hom, Iso.inv_hom_id,
    ← conjugateEquiv_associator_hom adj₀₁ adj₁₂ adj₂₃, conjugateEquiv_comp, Iso.hom_inv_id,
    conjugateEquiv_id]

end Conj

section Basic

theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.conj_shriekCartesianIso {U X Y P : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (f : Y ⟶ X)
    (p : P ⟶ U) (j' : P ⟶ Y) [IsOpenImmersion j'] (H : IsPullback p j' j f) :
    conjugateEquiv ((𝒜 p).comp (WeilConjectures.Etale.shriekAdj j')) ((WeilConjectures.Etale.shriekAdj j).comp (𝒜 f))
      (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j f p j' H).hom = (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j f p j' H).inv := by
  unfold WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso
  exact (WeilConjectures.TraceFormula.Glue.conj_leftAdjointUniq_ofNatIsoRight _ _ _).trans (Iso.symm_hom _)

theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.conj_shriekCompIso_inv {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (k : X ⟶ Y)
    [IsOpenImmersion k] :
    conjugateEquiv (WeilConjectures.Etale.shriekAdj (j ≫ k)) ((WeilConjectures.Etale.shriekAdj j).comp (WeilConjectures.Etale.shriekAdj k)) (WeilConjectures.Etale.shriekCompIso j k).inv =
      (WeilConjectures.Etale.restrCompIso j k).hom := by
  have h : conjugateEquiv ((WeilConjectures.Etale.shriekAdj j).comp (WeilConjectures.Etale.shriekAdj k)) (WeilConjectures.Etale.shriekAdj (j ≫ k))
      (WeilConjectures.Etale.shriekCompIso j k).hom = (WeilConjectures.Etale.restrCompIso j k).inv := by
    unfold WeilConjectures.Etale.shriekCompIso
    exact (WeilConjectures.TraceFormula.Glue.conj_leftAdjointUniq_ofNatIsoRight _ _ _).trans (Iso.symm_hom _)
  rw [← cancel_mono (WeilConjectures.Etale.restrCompIso j k).inv, Iso.hom_inv_id, ← h, conjugateEquiv_comp,
    Iso.hom_inv_id, conjugateEquiv_id]

theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.conj_descIso {X Y : Scheme.{0}} (π : Y ⟶ X) (F : Y ⟶ Y) (h : F ≫ π = π) :
    conjugateEquiv (𝒜 π) ((𝒜 π).comp (𝒜 F)) (WeilConjectures.CurveTrace.PullbackCoh.descIso π F h).hom =
      eqToHom (congrArg FiniteFields.Etale.smallEtalePushforward h.symm) ≫ (FiniteFields.Etale.smallEtalePushforwardComp F π).inv := by
  rw [WeilConjectures.CurveTrace.PullbackCoh.descIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, ← conjugateEquiv_comp _ (𝒜 (F ≫ π)) _,
    WeilConjectures.TraceFormula.Glue.eqToHom_conj h, WeilConjectures.TraceFormula.Glue.pullbackComp_conj_inv]

end Basic

section Setting

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U) [IsOpenImmersion j'] (πU : Ub ⟶ U) (π' : Ub' ⟶ U')
  (ι : Ub' ⟶ Ub) [IsOpenImmersion ι] (H₁ : IsPullback π' ι j' πU)
  (iU : Ub ⟶ Xb) [IsOpenImmersion iU]
  (σ : Xb ⟶ Xb) (FU : Ub ⟶ Ub) (F' : Ub' ⟶ Ub')
  (HU : IsPullback FU iU iU σ) (H' : IsPullback F' (ι ≫ iU) (ι ≫ iU) σ)
  (hU : FU ≫ πU = πU) (h' : F' ≫ π' = π')

theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.conj_Φab :
    conjugateEquiv ((𝒜 π').comp (WeilConjectures.Etale.shriekAdj (ι ≫ iU)))
        (((WeilConjectures.Etale.shriekAdj j').comp (𝒜 πU)).comp (WeilConjectures.Etale.shriekAdj iU)) (WeilConjectures.CurveTrace.PullbackCoh.Φab j' πU π' ι H₁ iU) =
      Functor.whiskerRight (WeilConjectures.Etale.restrCompIso ι iU).hom (FiniteFields.Etale.smallEtalePushforward π') ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (WeilConjectures.Etale.restr iU) (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j' πU π' ι H₁).inv := by
  rw [WeilConjectures.CurveTrace.PullbackCoh.Φab, ← conjugateEquiv_comp _ (((𝒜 π').comp (WeilConjectures.Etale.shriekAdj ι)).comp (WeilConjectures.Etale.shriekAdj iU)) _,
    ← conjugateEquiv_comp _ ((𝒜 π').comp ((WeilConjectures.Etale.shriekAdj ι).comp (WeilConjectures.Etale.shriekAdj iU))) _,
    conjugateEquiv_whiskerLeft, WeilConjectures.CurveTrace.PullbackCoh.conj_shriekCompIso_inv, conjugateEquiv_associator_hom,
    conjugateEquiv_whiskerRight, WeilConjectures.CurveTrace.PullbackCoh.conj_shriekCartesianIso]
  simp only [Category.assoc]

theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.conj_cohL :
    conjugateEquiv ((𝒜 π').comp (WeilConjectures.Etale.shriekAdj (ι ≫ iU)))
        ((((WeilConjectures.Etale.shriekAdj j').comp (𝒜 πU)).comp (WeilConjectures.Etale.shriekAdj iU)).comp (𝒜 σ))
        (WeilConjectures.CurveTrace.PullbackCoh.cohL j' πU π' ι H₁ iU σ F' H' h') =
      Functor.whiskerLeft (WeilConjectures.Etale.restr (ι ≫ iU))
          (eqToHom (congrArg FiniteFields.Etale.smallEtalePushforward h'.symm) ≫ (FiniteFields.Etale.smallEtalePushforwardComp F' π').inv) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso (ι ≫ iU) σ F' (ι ≫ iU) H').inv
          (FiniteFields.Etale.smallEtalePushforward π') ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (FiniteFields.Etale.smallEtalePushforward σ)
          (Functor.whiskerRight (WeilConjectures.Etale.restrCompIso ι iU).hom (FiniteFields.Etale.smallEtalePushforward π') ≫
            (Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft (WeilConjectures.Etale.restr iU) (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j' πU π' ι H₁).inv) := by
  rw [WeilConjectures.CurveTrace.PullbackCoh.cohL, ← conjugateEquiv_comp _ (((𝒜 π').comp (WeilConjectures.Etale.shriekAdj (ι ≫ iU))).comp (𝒜 σ)) _,
    ← conjugateEquiv_comp _ ((𝒜 π').comp ((WeilConjectures.Etale.shriekAdj (ι ≫ iU)).comp (𝒜 σ))) _,
    ← conjugateEquiv_comp _ ((𝒜 π').comp ((𝒜 F').comp (WeilConjectures.Etale.shriekAdj (ι ≫ iU)))) _,
    ← conjugateEquiv_comp _ (((𝒜 π').comp (𝒜 F')).comp (WeilConjectures.Etale.shriekAdj (ι ≫ iU))) _,
    conjugateEquiv_whiskerRight, WeilConjectures.CurveTrace.PullbackCoh.conj_descIso, WeilConjectures.CurveTrace.PullbackCoh.conj_associator_inv, conjugateEquiv_whiskerLeft,
    WeilConjectures.CurveTrace.PullbackCoh.conj_shriekCartesianIso, conjugateEquiv_associator_hom, conjugateEquiv_whiskerRight, WeilConjectures.CurveTrace.PullbackCoh.conj_Φab]
  simp only [Category.assoc]

theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.conj_cohR :
    conjugateEquiv ((𝒜 π').comp (WeilConjectures.Etale.shriekAdj (ι ≫ iU)))
        ((((WeilConjectures.Etale.shriekAdj j').comp (𝒜 πU)).comp (WeilConjectures.Etale.shriekAdj iU)).comp (𝒜 σ))
        (WeilConjectures.CurveTrace.PullbackCoh.cohR j' πU π' ι H₁ iU σ FU HU hU) =
      Functor.whiskerRight (WeilConjectures.Etale.restrCompIso ι iU).hom (FiniteFields.Etale.smallEtalePushforward π') ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (WeilConjectures.Etale.restr iU) (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j' πU π' ι H₁).inv ≫
        Functor.whiskerLeft (WeilConjectures.Etale.restr iU)
          (Functor.whiskerRight (eqToHom (congrArg FiniteFields.Etale.smallEtalePushforward hU.symm) ≫
            (FiniteFields.Etale.smallEtalePushforwardComp FU πU).inv) (WeilConjectures.Etale.restr j') ≫ (Functor.associator _ _ _).hom) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso iU σ FU iU HU).inv
          (FiniteFields.Etale.smallEtalePushforward πU ⋙ WeilConjectures.Etale.restr j') ≫
        (Functor.associator _ _ _).hom := by
  rw [WeilConjectures.CurveTrace.PullbackCoh.cohR, ← conjugateEquiv_comp _ (((WeilConjectures.Etale.shriekAdj j').comp (𝒜 πU)).comp
      ((WeilConjectures.Etale.shriekAdj iU).comp (𝒜 σ))) _,
    ← conjugateEquiv_comp _ (((WeilConjectures.Etale.shriekAdj j').comp (𝒜 πU)).comp ((𝒜 FU).comp (WeilConjectures.Etale.shriekAdj iU))) _,
    ← conjugateEquiv_comp _ ((((WeilConjectures.Etale.shriekAdj j').comp (𝒜 πU)).comp (𝒜 FU)).comp (WeilConjectures.Etale.shriekAdj iU)) _,
    ← conjugateEquiv_comp _ (((WeilConjectures.Etale.shriekAdj j').comp (𝒜 πU)).comp (WeilConjectures.Etale.shriekAdj iU)) _,
    WeilConjectures.CurveTrace.PullbackCoh.conj_Φab, conjugateEquiv_whiskerRight,
    ← conjugateEquiv_comp _ ((WeilConjectures.Etale.shriekAdj j').comp ((𝒜 πU).comp (𝒜 FU))) _,
    conjugateEquiv_whiskerLeft, WeilConjectures.CurveTrace.PullbackCoh.conj_descIso, conjugateEquiv_associator_hom, WeilConjectures.CurveTrace.PullbackCoh.conj_associator_inv,
    conjugateEquiv_whiskerLeft, WeilConjectures.CurveTrace.PullbackCoh.conj_shriekCartesianIso, conjugateEquiv_associator_hom]
  simp only [Category.assoc]

end Setting


theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.hom_ext_into {X B U' : Scheme.{0}} (k : B ⟶ X) [IsOpenImmersion k] (π' : B ⟶ U')
    (W : U'.Etale) {T : X.Etale}
    {m₁ m₂ : T ⟶ (WeilConjectures.Etale.etaleMap k).obj ((FiniteFields.Etale.smallEtaleBaseChange π').obj W)}
    (h : m₁.left ≫ pullback.fst W.hom π' = m₂.left ≫ pullback.fst W.hom π') : m₁ = m₂ := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext h
  rw [← cancel_mono k]
  have w₁ := MorphismProperty.Over.w m₁
  have w₂ := MorphismProperty.Over.w m₂
  simp only [Category.assoc]
  exact w₁.trans w₂.symm

theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.restrCartesianPushforwardIso_inv_app_app {U X Y P : Scheme.{0}} (j : U ⟶ X)
    [IsOpenImmersion j] (f : Y ⟶ X) (p : P ⟶ U) (j' : P ⟶ Y) [IsOpenImmersion j']
    (H : IsPullback p j' j f) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) (W : U.Etale) :
    ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j f p j' H).inv.app G).hom.app (op W) =
      G.obj.map ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso j f p j' H).inv.app W).op := rfl

theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.restrCompIso_hom_app_app {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (k : X ⟶ Y)
    [IsOpenImmersion k] (G : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) (W : U.Etale) :
    ((WeilConjectures.Etale.restrCompIso j k).hom.app G).hom.app (op W) =
      G.obj.map ((WeilConjectures.Etale.etaleMapCompIso j k).inv.app W).op := by
  simp [WeilConjectures.Etale.restrCompIso]
  exact Category.comp_id _

theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.restr_map_app {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {A B : FiniteFields.Etale.SmallEtaleAbelianSheaf X} (α : A ⟶ B) (W : U.Etale) :
    ((WeilConjectures.Etale.restr j).map α).hom.app (op W) = α.hom.app (op ((WeilConjectures.Etale.etaleMap j).obj W)) := rfl


theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.pushforwardComp_inv_restr_app_app {S T R X : Scheme.{0}} (k : S ⟶ X) [IsOpenImmersion k]
    (f : S ⟶ T) (g : T ⟶ R) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (V : R.Etale) :
    ((FiniteFields.Etale.smallEtalePushforwardComp f g).inv.app ((WeilConjectures.Etale.restr k).obj G)).hom.app (op V) =
      G.obj.map ((WeilConjectures.Etale.etaleMap k).map (MorphismProperty.Over.homMk
        (pullback.lift (pullback.fst (pullback.snd V.hom g) f ≫ pullback.fst V.hom g)
          (pullback.snd (pullback.snd V.hom g) f)
          (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc]))
        (pullback.lift_snd _ _ _) trivial :
          (FiniteFields.Etale.smallEtaleBaseChange f).obj ((FiniteFields.Etale.smallEtaleBaseChange g).obj V) ⟶
            (FiniteFields.Etale.smallEtaleBaseChange (f ≫ g)).obj V)).op := by
  rw [WeilConjectures.Etale.smallEtalePushforwardComp_inv_app_app]
  rfl


theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.eqToHom_restr_app_app {S T X : Scheme.{0}} (k : S ⟶ X) [IsOpenImmersion k]
    {g g' : S ⟶ T} (e : g = g') (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (V : T.Etale) :
    ((eqToHom (congrArg FiniteFields.Etale.smallEtalePushforward e)).app ((WeilConjectures.Etale.restr k).obj G)).hom.app (op V) =
      G.obj.map ((WeilConjectures.Etale.etaleMap k).map (MorphismProperty.Over.homMk
        (pullback.lift (pullback.fst V.hom g') (pullback.snd V.hom g')
          (by rw [pullback.condition, e]))
        (pullback.lift_snd _ _ _) trivial :
          (FiniteFields.Etale.smallEtaleBaseChange g').obj V ⟶ (FiniteFields.Etale.smallEtaleBaseChange g).obj V)).op := by
  subst e
  rw [WeilConjectures.Etale.smallEtalePushforward_eqToHom_app_app (rfl : g = g)]
  rfl


theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.proj_comp {X : Scheme.{0}} {A B C : X.Etale} (a : A ⟶ B) (b : B ⟶ C) {R : Scheme.{0}}
    {pA : A.left ⟶ R} {pB : B.left ⟶ R} {pC : C.left ⟶ R} (hb : b.left ≫ pC = pB)
    (ha : a.left ≫ pB = pA) : (a ≫ b).left ≫ pC = pA := by
  change (a.left ≫ b.left) ≫ pC = pA
  rw [Category.assoc, hb, ha]


theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.bc_proj {S T : Scheme.{0}} (π : S ⟶ T) {A B : T.Etale} (a : A ⟶ B) {R : Scheme.{0}}
    {pA : A.left ⟶ R} {pB : B.left ⟶ R} (h : a.left ≫ pB = pA) :
    ((FiniteFields.Etale.smallEtaleBaseChange π).map a).left ≫ pullback.fst B.hom π ≫ pB =
      pullback.fst A.hom π ≫ pA := by
  have e : ((FiniteFields.Etale.smallEtaleBaseChange π).map a).left ≫ pullback.fst B.hom π =
      pullback.fst A.hom π ≫ a.left := by
    change pullback.lift (pullback.fst A.hom π ≫ a.left) (pullback.snd A.hom π) _ ≫
      pullback.fst B.hom π = _
    exact pullback.lift_fst _ _ _
  rw [← Category.assoc, e, Category.assoc, h]

theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.iso_inv_fst_assoc' {P X Y Z : Scheme.{0}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) {R : Scheme.{0}} (k : X ⟶ R) :
    h.isoPullback.inv ≫ fst ≫ k = pullback.fst f g ≫ k := by
  rw [← Category.assoc, h.isoPullback_inv_fst]

section Setting2

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U) [IsOpenImmersion j'] (πU : Ub ⟶ U) (π' : Ub' ⟶ U')
  (ι : Ub' ⟶ Ub) [IsOpenImmersion ι] (H₁ : IsPullback π' ι j' πU)
  (iU : Ub ⟶ Xb) [IsOpenImmersion iU]
  (σ : Xb ⟶ Xb) (FU : Ub ⟶ Ub) (F' : Ub' ⟶ Ub')
  (HU : IsPullback FU iU iU σ) (H' : IsPullback F' (ι ≫ iU) (ι ≫ iU) σ)
  (hU : FU ≫ πU = πU) (h' : F' ≫ π' = π')

set_option maxHeartbeats 400000 in
theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.coh_right :
    Functor.whiskerLeft (WeilConjectures.Etale.restr (ι ≫ iU))
          (eqToHom (congrArg FiniteFields.Etale.smallEtalePushforward h'.symm) ≫ (FiniteFields.Etale.smallEtalePushforwardComp F' π').inv) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso (ι ≫ iU) σ F' (ι ≫ iU) H').inv
          (FiniteFields.Etale.smallEtalePushforward π') ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (FiniteFields.Etale.smallEtalePushforward σ)
          (Functor.whiskerRight (WeilConjectures.Etale.restrCompIso ι iU).hom (FiniteFields.Etale.smallEtalePushforward π') ≫
            (Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft (WeilConjectures.Etale.restr iU) (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j' πU π' ι H₁).inv) =
      Functor.whiskerRight (WeilConjectures.Etale.restrCompIso ι iU).hom (FiniteFields.Etale.smallEtalePushforward π') ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (WeilConjectures.Etale.restr iU) (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j' πU π' ι H₁).inv ≫
        Functor.whiskerLeft (WeilConjectures.Etale.restr iU)
          (Functor.whiskerRight (eqToHom (congrArg FiniteFields.Etale.smallEtalePushforward hU.symm) ≫
            (FiniteFields.Etale.smallEtalePushforwardComp FU πU).inv) (WeilConjectures.Etale.restr j') ≫ (Functor.associator _ _ _).hom) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso iU σ FU iU HU).inv
          (FiniteFields.Etale.smallEtalePushforward πU ⋙ WeilConjectures.Etale.restr j') ≫
        (Functor.associator _ _ _).hom := by
  apply NatTrans.ext
  funext G
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun W => ?_)
  obtain ⟨W⟩ := W
  have site_eq :
      (FiniteFields.Etale.smallEtaleBaseChange σ).map
          ((WeilConjectures.Etale.etaleMap iU).map ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso j' πU π' ι H₁).inv.app W)) ≫
        (FiniteFields.Etale.smallEtaleBaseChange σ).map
          ((WeilConjectures.Etale.etaleMapCompIso ι iU).inv.app ((FiniteFields.Etale.smallEtaleBaseChange π').obj W)) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso (ι ≫ iU) σ F' (ι ≫ iU) H').inv.app
          ((FiniteFields.Etale.smallEtaleBaseChange π').obj W) ≫
        (WeilConjectures.Etale.etaleMap (ι ≫ iU)).map (MorphismProperty.Over.homMk
          (pullback.lift (pullback.fst (pullback.snd W.hom π') F' ≫ pullback.fst W.hom π')
            (pullback.snd (pullback.snd W.hom π') F')
            (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
              Category.assoc]))
          (pullback.lift_snd _ _ _) trivial :
            (FiniteFields.Etale.smallEtaleBaseChange F').obj ((FiniteFields.Etale.smallEtaleBaseChange π').obj W) ⟶
              (FiniteFields.Etale.smallEtaleBaseChange (F' ≫ π')).obj W) ≫
        (WeilConjectures.Etale.etaleMap (ι ≫ iU)).map (MorphismProperty.Over.homMk
          (pullback.lift (pullback.fst W.hom (F' ≫ π')) (pullback.snd W.hom (F' ≫ π'))
            (by rw [pullback.condition, h']))
          (pullback.lift_snd _ _ _) trivial :
            (FiniteFields.Etale.smallEtaleBaseChange (F' ≫ π')).obj W ⟶ (FiniteFields.Etale.smallEtaleBaseChange π').obj W) =
      (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso iU σ FU iU HU).inv.app
          ((FiniteFields.Etale.smallEtaleBaseChange πU).obj ((WeilConjectures.Etale.etaleMap j').obj W)) ≫
        (WeilConjectures.Etale.etaleMap iU).map (MorphismProperty.Over.homMk
          (pullback.lift (pullback.fst (pullback.snd ((WeilConjectures.Etale.etaleMap j').obj W).hom πU) FU ≫
              pullback.fst ((WeilConjectures.Etale.etaleMap j').obj W).hom πU)
            (pullback.snd (pullback.snd ((WeilConjectures.Etale.etaleMap j').obj W).hom πU) FU)
            (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
              Category.assoc]))
          (pullback.lift_snd _ _ _) trivial :
            (FiniteFields.Etale.smallEtaleBaseChange FU).obj ((FiniteFields.Etale.smallEtaleBaseChange πU).obj ((WeilConjectures.Etale.etaleMap j').obj W)) ⟶
              (FiniteFields.Etale.smallEtaleBaseChange (FU ≫ πU)).obj ((WeilConjectures.Etale.etaleMap j').obj W)) ≫
        (WeilConjectures.Etale.etaleMap iU).map (MorphismProperty.Over.homMk
          (pullback.lift (pullback.fst ((WeilConjectures.Etale.etaleMap j').obj W).hom (FU ≫ πU))
            (pullback.snd ((WeilConjectures.Etale.etaleMap j').obj W).hom (FU ≫ πU))
            (by rw [pullback.condition, hU]))
          (pullback.lift_snd _ _ _) trivial :
            (FiniteFields.Etale.smallEtaleBaseChange (FU ≫ πU)).obj ((WeilConjectures.Etale.etaleMap j').obj W) ⟶
              (FiniteFields.Etale.smallEtaleBaseChange πU).obj ((WeilConjectures.Etale.etaleMap j').obj W)) ≫
        (WeilConjectures.Etale.etaleMap iU).map ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso j' πU π' ι H₁).inv.app W) ≫
        (WeilConjectures.Etale.etaleMapCompIso ι iU).inv.app ((FiniteFields.Etale.smallEtaleBaseChange π').obj W) := by
    apply WeilConjectures.CurveTrace.PullbackCoh.hom_ext_into
    refine Eq.trans
      (WeilConjectures.CurveTrace.PullbackCoh.proj_comp _ _ (WeilConjectures.CurveTrace.PullbackCoh.proj_comp _ _ (WeilConjectures.CurveTrace.PullbackCoh.proj_comp _ _
        (WeilConjectures.CurveTrace.PullbackCoh.proj_comp _ _ (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _))
        (WeilConjectures.CurveTrace.PullbackCoh.iso_inv_fst_assoc' _ _)) (WeilConjectures.CurveTrace.PullbackCoh.bc_proj _ _ (Category.id_comp _)))
        (WeilConjectures.CurveTrace.PullbackCoh.bc_proj _ _ (IsPullback.isoPullback_inv_fst _)))
      (Eq.symm (WeilConjectures.CurveTrace.PullbackCoh.proj_comp _ _ (WeilConjectures.CurveTrace.PullbackCoh.proj_comp _ _ (WeilConjectures.CurveTrace.PullbackCoh.proj_comp _ _
        (WeilConjectures.CurveTrace.PullbackCoh.proj_comp _ _ (Category.id_comp _) (IsPullback.isoPullback_inv_fst _))
        (pullback.lift_fst _ _ _)) (pullback.lift_fst _ _ _)) (WeilConjectures.CurveTrace.PullbackCoh.iso_inv_fst_assoc' _ _)))
  have key := congrArg (fun m => G.obj.map (Quiver.Hom.op m)) site_eq
  simp only [op_comp, CategoryTheory.Functor.map_comp, Category.assoc] at key
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj, Functor.comp_map,
    Category.id_comp, Category.comp_id, WeilConjectures.Etale.sheafHom_comp_app, WeilConjectures.Etale.smallEtalePushforward_map_app,
    WeilConjectures.CurveTrace.PullbackCoh.pushforwardComp_inv_restr_app_app, WeilConjectures.CurveTrace.PullbackCoh.restrCartesianPushforwardIso_inv_app_app,
    WeilConjectures.CurveTrace.PullbackCoh.restrCompIso_hom_app_app, WeilConjectures.CurveTrace.PullbackCoh.restr_map_app, WeilConjectures.Etale.smallEtalePushforward_obj_map, Category.assoc,
    op_comp, CategoryTheory.Functor.map_comp]
  erw [WeilConjectures.CurveTrace.PullbackCoh.eqToHom_restr_app_app (ι ≫ iU) h'.symm G, WeilConjectures.CurveTrace.PullbackCoh.eqToHom_restr_app_app iU hU.symm G]
  exact key


theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.cohL_eq_cohR :
    WeilConjectures.CurveTrace.PullbackCoh.cohL j' πU π' ι H₁ iU σ F' H' h' = WeilConjectures.CurveTrace.PullbackCoh.cohR j' πU π' ι H₁ iU σ FU HU hU :=
  (conjugateEquiv ((𝒜 π').comp (WeilConjectures.Etale.shriekAdj (ι ≫ iU)))
    ((((WeilConjectures.Etale.shriekAdj j').comp (𝒜 πU)).comp (WeilConjectures.Etale.shriekAdj iU)).comp (𝒜 σ))).injective
    ((WeilConjectures.CurveTrace.PullbackCoh.conj_cohL j' πU π' ι H₁ iU σ F' H' h').trans
      ((WeilConjectures.CurveTrace.PullbackCoh.coh_right j' πU π' ι H₁ iU σ FU F' HU H' hU h').trans
        (WeilConjectures.CurveTrace.PullbackCoh.conj_cohR j' πU π' ι H₁ iU σ FU HU hU).symm))


theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.cohL_eq_cohR_app (A : FiniteFields.Etale.SmallEtaleAbelianSheaf U') :
    (FiniteFields.Etale.smallEtalePullback σ).map ((WeilConjectures.CurveTrace.PullbackCoh.Φab j' πU π' ι H₁ iU).app A) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso (ι ≫ iU) σ F' (ι ≫ iU) H').hom.app ((FiniteFields.Etale.smallEtalePullback π').obj A) ≫
        (WeilConjectures.Etale.shriek (ι ≫ iU)).map ((WeilConjectures.CurveTrace.PullbackCoh.descIso π' F' h').hom.app A) =
      (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso iU σ FU iU HU).hom.app
          ((FiniteFields.Etale.smallEtalePullback πU).obj ((WeilConjectures.Etale.shriek j').obj A)) ≫
        (WeilConjectures.Etale.shriek iU).map ((WeilConjectures.CurveTrace.PullbackCoh.descIso πU FU hU).hom.app ((WeilConjectures.Etale.shriek j').obj A)) ≫
        (WeilConjectures.CurveTrace.PullbackCoh.Φab j' πU π' ι H₁ iU).app A := by
  have h := NatTrans.congr_app (WeilConjectures.CurveTrace.PullbackCoh.cohL_eq_cohR j' πU π' ι H₁ iU σ FU F' HU H' hU h') A
  simp only [WeilConjectures.CurveTrace.PullbackCoh.cohL, WeilConjectures.CurveTrace.PullbackCoh.cohR, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp] at h
  exact h

end Setting2

section Geom

open WeilConjectures.CurveTrace.Trace CompactFrobenius

end Geom

section LambdaForget

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

section PhiLambda

end PhiLambda

section PhiLambdaCoh

end PhiLambdaCoh

end LambdaForget

section PhiLambdaGen

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

end PhiLambdaGen

section OpenSide

open WeilConjectures.CurveTrace.Trace CoefficientComplex CoefficientComplex.Coefficients
  CompactFrobenius FrameClass.DerivedLocal

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end OpenSide

end WeilConjectures.CurveTrace.PullbackCoh

end


