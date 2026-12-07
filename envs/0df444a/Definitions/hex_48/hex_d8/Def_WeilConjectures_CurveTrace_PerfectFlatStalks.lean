-- Prove2me | Definitions.hex_48.hex_d8.Def_WeilConjectures_CurveTrace_PerfectFlatStalks
-- name    : WeilConjectures_CurveTrace_PerfectFlatStalks
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:41.994426+00:00
-- url     : https://prove2.me/theorems/48d84044-03df-5de3-a5e1-ff8de719d24f
-- title:
--   Sheaves of $\mathbb Z/n$-modules with flat stalks; constant sheaves with projective value have flat stalks
-- statement:
--   Let $X$ be a scheme and $F$ an abelian sheaf on its small étale site with $n\cdot\mathrm{id}_F=0$, so that each stalk of $F$ is a $\mathbb Z/n$-module.
--
--   - `FlatStalks`: the property that for every separably closed field $\Omega$ and every geometric point $s\colon\operatorname{Spec}\Omega\to X$, the stalk $F_s$ is a flat $\mathbb Z/n$-module.
--   - `constantStalkLinearEquiv`: for a $\mathbb Z/n$-module $M$ and a geometric point $s$, a $\mathbb Z/n$-linear isomorphism between the stalk at $s$ of the constant sheaf $\underline M_X$ and $M$.
--   - `constantModule_flatStalks`: if $M$ is a projective $\mathbb Z/n$-module, the constant sheaf $\underline M_X$ has flat stalks.
--
--   **Formalization Note.** Schemes are in universe $0$, $\Omega$ ranges over fields in `Type`, and $M$ is in universe $1$. A local instance records that the stalk functor is additive. In the compiled signatures, some hypotheses declared as variables in the file are absent: `(hF : n • 𝟙 F = 0)` is not a hypothesis of `constantStalkLinearEquiv`, `constantModule_flatStalks`. The file also declares the local instance `flatStalks_fibre_additive`, not named above.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_97.hex_bc.Def_WeilConjectures_CurveTrace_PerfectConstantFibres
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

local instance _root_.WeilConjectures.CurveTrace.flatStalks_fibre_additive {T : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ T) : (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).Additive :=
  Functor.additive_of_preserves_binary_products _

variable {X : Scheme.{0}} (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (n : ℕ) (hF : n • 𝟙 F = 0)


def _root_.WeilConjectures.CurveTrace.FlatStalks : Prop := ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
  let B := (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj F
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)) n F hF)
  Module.Flat (ZMod n) B

variable (M : ModuleCat.{1} (ZMod n))

def _root_.WeilConjectures.CurveTrace.constantStalkLinearEquiv {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    let F := WeilConjectures.Etale.const X (AddCommGrpCat.of M)
    let hF := WeilConjectures.CurveTrace.constantModuleKilled n M X
    let B := (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj F
    letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B
      (WeilConjectures.CurveTrace.TorsionActions.throughKilled (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)) n F hF)
    B ≃ₗ[ZMod n] M := by
  let F := WeilConjectures.Etale.const X (AddCommGrpCat.of M)
  let hF := WeilConjectures.CurveTrace.constantModuleKilled n M X
  let B := (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj F
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)) n F hF)
  let e : B ≃+ M := (WeilConjectures.CurveTrace.ConstantFibres.sheafIso (Scheme.pointSmallEtale s)
    (AddCommGrpCat.of M)).addCommGroupIsoToAddEquiv
  exact { toAddEquiv := e, map_smul' := ZMod.map_smul e.toAddMonoidHom }

theorem _root_.WeilConjectures.CurveTrace.constantModule_flatStalks [Module.Projective (ZMod n) M] :
    WeilConjectures.CurveTrace.FlatStalks (WeilConjectures.Etale.const X (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M X) := by
  intro Ω _ _ s
  let F := WeilConjectures.Etale.const X (AddCommGrpCat.of M)
  let hF := WeilConjectures.CurveTrace.constantModuleKilled n M X
  let B := (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj F
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)) n F hF)
  letI : Module.Projective (ZMod n) B := Module.Projective.of_equiv' (WeilConjectures.CurveTrace.constantStalkLinearEquiv n M s).symm
  infer_instance

end WeilConjectures.CurveTrace

end


