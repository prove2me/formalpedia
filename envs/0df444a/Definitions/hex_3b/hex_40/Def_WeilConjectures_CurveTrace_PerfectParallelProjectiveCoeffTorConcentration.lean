-- Prove2me | Definitions.hex_3b.hex_40.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorConcentration
-- name    : WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorConcentration
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:18:49.992637+00:00
-- url     : https://prove2.me/theorems/3b40d7f8-e820-51ff-ba27-e07fd55ccb16
-- title:
--   A complex of sheaves of $\mathbb Z/n$-modules with stalkwise Tor-amplitude in $[a,b]$ has cohomology sheaves concentrated in $[a,b]$
-- statement:
--   Let $X$ be a scheme and $n$ a natural number. `Sheaves X n` is the category of sheaves of $\mathbb Z/n$-modules on the small étale site of $X$; complexes are cochain complexes in it indexed by $\mathbb Z$. For a complex $K$ bounded above by `bound`, `StalkHasTorAmplitude n K bound a b` says that at every geometric point the stalk complex has Tor-amplitude in $[a,b]$ as an object of the derived category of $\mathbb Z/n$-modules.
--
--   - `native_isZero_of_geometric_stalks`: a sheaf of $\mathbb Z/n$-modules whose stalks at all geometric points (with values in separably closed fields) are zero is zero.
--   - `stalkHasTorAmplitude_homology_isZero`: if $K$ has stalkwise Tor-amplitude in $[a,b]$, then $H^q(K)=0$ for $q<a$ and for $q>b$.
--   - `stalkHasTorAmplitude_isLE`, `stalkHasTorAmplitude_isGE`: in that case $K$ is cohomologically bounded above by $b$ and below by $a$.
--
--   All declarations are in the namespace `ProjectiveCoeff.Tor`.
--
--   **Formalization Note.** Schemes are in universe $0$. A local instance records that the fibre functor of sheaves of $\mathbb Z/n$-modules is additive. The file also declares the local instance `concentrationNativeStalkAdditive`, not named above.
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
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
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
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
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
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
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
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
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
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_ad.hex_4d.Def_WeilConjectures_CurveTrace_PerfectCanonicalExactReflection
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_96.hex_46.Def_WeilConjectures_CurveTrace_PerfectGodementFamily
import Definitions.hex_f0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyExact
import Definitions.hex_32.hex_84.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorUnit
import Definitions.hex_8e.hex_eb.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorIntrinsic
import Definitions.hex_4e.hex_b9.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorStalks
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.perfectParallelProjectiveCoeffTorIntrinsicAdditive
attribute [local instance] WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.perfectParallelProjectiveCoeffTorStalksAdditive

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ProjectiveCoeff.Tor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (n : ℕ)

local instance _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.concentrationNativeStalkAdditive
    (Φ : GrothendieckTopology.Point.{0} (FiniteFields.Etale.smallEtaleSiteTopology X)) :
    (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).Additive :=
  Functor.additive_of_preserves_binary_products _

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.native_isZero_of_geometric_stalks
    (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)
    (h : ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      IsZero (((Scheme.pointSmallEtale s).sheafFiber (A := ModuleCat.{1} (ZMod n))).obj F)) : IsZero F := by
  let G := (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj F
  have hg : IsZero ((WeilConjectures.CurveTrace.Godement.fibres X).obj G) := by
    apply (Functor.isZero_iff _).2
    rintro ⟨x⟩
    let s := WeilConjectures.Etale.geomPt X x
    have hn := (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).map_isZero (h _ s)
    exact hn.of_iso ((WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkForgetIso n (Scheme.pointSmallEtale s)).app F)
  have hG : IsZero G := by
    rw [IsZero.iff_id_eq_zero]
    apply (WeilConjectures.CurveTrace.Godement.fibres X).map_injective
    change (WeilConjectures.CurveTrace.Godement.fibres X).map (𝟙 G) = (WeilConjectures.CurveTrace.Godement.fibres X).map (0 : G ⟶ G)
    rw [(WeilConjectures.CurveTrace.Godement.fibres X).map_id, (WeilConjectures.CurveTrace.Godement.fibres X).map_zero]
    exact hg.eq_of_src _ _
  rw [IsZero.iff_id_eq_zero]
  apply (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map_injective
  change (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map (𝟙 F) =
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map (0 : F ⟶ F)
  rw [(WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map_id,
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map_zero]
  exact hG.eq_of_src _ _


theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHasTorAmplitude_homology_isZero
    (K : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ)
    (bound a b : ℤ) [K.IsLE bound] (h : WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.StalkHasTorAmplitude n K bound a b)
    (q : ℤ) (hq : q < a ∨ b < q) : IsZero (K.homology q) := by
  apply WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.native_isZero_of_geometric_stalks n (K.homology q)
  intro Ω _ _ s
  let Φ := Scheme.pointSmallEtale s
  let L := (((Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).mapHomologicalComplex (.up ℤ)).obj K)
  have hD := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.moduleHasTorAmplitude_homology_isZero (DerivedCategory.Q.obj L)
    bound a b (h Ω s) q hq
  have hL : IsZero (L.homology q) := hD.of_iso
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod n)) q).app L).symm
  exact hL.of_iso (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHomologyIso n Φ K q).symm


theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHasTorAmplitude_isLE
    (K : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ)
    (bound a b : ℤ) [K.IsLE bound] (h : WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.StalkHasTorAmplitude n K bound a b) :
    K.IsLE b := by
  rw [CochainComplex.isLE_iff]
  intro q hq
  rw [exactAt_iff_isZero_homology]
  exact WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHasTorAmplitude_homology_isZero n K bound a b h q (Or.inr hq)


theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHasTorAmplitude_isGE
    (K : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ)
    (bound a b : ℤ) [K.IsLE bound] (h : WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.StalkHasTorAmplitude n K bound a b) :
    K.IsGE a := by
  rw [CochainComplex.isGE_iff]
  intro q hq
  rw [exactAt_iff_isZero_homology]
  exact WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHasTorAmplitude_homology_isZero n K bound a b h q (Or.inl hq)

end WeilConjectures.CurveTrace.ProjectiveCoeff.Tor

end


