-- Prove2me | Definitions.hex_95.hex_1f.Def_WeilConjectures_CurveTrace_PerfectClosedFlatStalks
-- name    : WeilConjectures_CurveTrace_PerfectClosedFlatStalks
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:07:47.419834+00:00
-- url     : https://prove2.me/theorems/951fc83d-271d-5404-b5c0-26d4bfe072d3
-- title:
--   Pushforward along a closed immersion preserves flatness of stalks of $n$-torsion sheaves
-- statement:
--   Let $i\colon Z\to X$ be a closed immersion of schemes and $F$ an abelian sheaf on the small étale site of $Z$ with $n\cdot\mathrm{id}_F=0$. A sheaf killed by $n$ has flat stalks (`FlatStalks`) if its stalk at every geometric point (with values in a separably closed field) is a flat $\mathbb Z/n$-module.
--
--   The file proves one statement.
--
--   - `closedPushforward_flatStalks`: if $F$ has flat stalks, then $i_*F$ has flat stalks.
--
--   **Formalization Note.** Schemes are in universe $0$. A local instance records that stalk functors are additive. The file also declares the local instance `closedFlatStalks_fibre_additive`, not named above.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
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
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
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
import Mathlib.LinearAlgebra.DirectSum.Finite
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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_70.hex_cd.Def_WeilConjectures_CurveTrace_PerfectClosedPointLift
import Definitions.hex_48.hex_d8.Def_WeilConjectures_CurveTrace_PerfectFlatStalks
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_c7.hex_c8.Def_WeilConjectures_P1Proper_N18Finite
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_3e.hex_ac.Thm_WeilConjectures_CurveTrace_closedPushforwardFibre_zero_outside
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.flatStalks_fibre_additive

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

local instance _root_.WeilConjectures.CurveTrace.closedFlatStalks_fibre_additive {T : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ T) : (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).Additive :=
  Functor.additive_of_preserves_binary_products _

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (n : ℕ) (hF : n • 𝟙 F = 0)

theorem _root_.WeilConjectures.CurveTrace.closedPushforward_flatStalks (hp : WeilConjectures.CurveTrace.FlatStalks F n hF) :
    WeilConjectures.CurveTrace.FlatStalks ((FiniteFields.Etale.smallEtalePushforward i).obj F) n
      (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePushforward i) n F hF) := by
  intro Ω _ _ s
  classical
  let B := (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj ((FiniteFields.Etale.smallEtalePushforward i).obj F)
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)) n ((FiniteFields.Etale.smallEtalePushforward i).obj F)
      (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePushforward i) n F hF))
  by_cases hs : s default ∈ Set.range i
  · obtain ⟨t, ht⟩ := WeilConjectures.CurveTrace.exists_closedPoint_lift i s hs
    let C := (WeilConjectures.Etale.sf (Scheme.pointSmallEtale t)).obj F
    letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n C
      (WeilConjectures.CurveTrace.TorsionActions.throughKilled (WeilConjectures.Etale.sf (Scheme.pointSmallEtale t)) n F hF)
    letI : Module.Flat (ZMod n) C := hp Ω t
    let j : B ≅ C := by
      have e := WeilConjectures.CurveTrace.closedPushforwardFibreIso i F t
      rw [ht] at e
      exact e
    let e : B ≃ₗ[ZMod n] C :=
      { toAddEquiv := j.addCommGroupIsoToAddEquiv,
        map_smul' := ZMod.map_smul j.addCommGroupIsoToAddEquiv.toAddMonoidHom }
    exact Module.Flat.of_linearEquiv e
  · letI : Subsingleton B := AddCommGrpCat.isZero_iff_subsingleton.1
      (WeilConjectures.CurveTrace.closedPushforwardFibre_zero_outside i s F hs)
    infer_instance

end WeilConjectures.CurveTrace

end


