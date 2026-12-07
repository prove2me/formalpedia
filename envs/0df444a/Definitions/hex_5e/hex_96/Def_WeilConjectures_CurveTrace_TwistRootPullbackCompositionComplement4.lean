-- Prove2me | Definitions.hex_5e.hex_96.Def_WeilConjectures_CurveTrace_TwistRootPullbackCompositionComplement4
-- name    : WeilConjectures_CurveTrace_TwistRootPullbackCompositionComplement4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T11:03:35.187232+00:00
-- url     : https://prove2.me/theorems/5e966f4b-4301-5fd2-8a85-daea2a309cda
-- title:
--   On derived global sections, the maps given by pullback along two composable isomorphisms of schemes followed by coefficient maps compose to the map for the composite isomorphism
-- statement:
--   Let $g\colon W\to X$ and $f\colon X\to Y$ be isomorphisms of schemes; sheaves are abelian sheaves on small étale sites. For an isomorphism $u$, a sheaf $A$ on its target and a morphism $\theta\colon u^*A\to H$, `Godement.pullbackCoefficientOnDerived u A θ` is the morphism $R\Gamma(A)\to R\Gamma(H)$ given by pullback along $u$ followed by the map induced by $\theta$; the statements are equalities in the derived category of abelian groups.
--
--   - `Godement.pullbackCoefficientOnDerived_trans_id`: for a sheaf $F$ on $Y$, the morphism for $f$ and the identity of $f^*F$, followed by the morphism for $g$ and the identity of $g^*f^*F$, equals the morphism for $f\circ g$ and the canonical isomorphism $(f\circ g)^*F\cong g^*f^*F$.
--   - `Godement.pullbackCoefficientOnDerived_trans`: for sheaves $F$ on $Y$, $H$ on $X$, $K$ on $W$ and morphisms $a\colon f^*F\to H$, $b\colon g^*H\to K$, the morphism for $(f,a)$ followed by the morphism for $(g,b)$ equals the morphism for $f\circ g$ and the composite of $(f\circ g)^*F\cong g^*f^*F$, $g^*a$ and $b$.
--
--   **Formalization Note.** Schemes are in universe $0$. The suffix `Complement4` records that this bundle is one part of a file cut into several bundles. The file also declares an isomorphism $u\colon S\to T$ as a variable that these statements do not use.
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
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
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
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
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
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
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
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_0b.hex_ed.Def_WeilConjectures_CurveTrace_PerfectGodementNativeGroupSquare
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_1a.hex_b1.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
import Definitions.hex_a9.hex_af.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficientComposition
import Definitions.hex_a9.hex_28.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficientNaturality
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_c5.hex_8b.Def_WeilConjectures_CurveTrace_TwistRootPullbackCompositionComplement3
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable {W X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (g : W ⟶ X) [IsIso g]

section Strict

variable {S T : Scheme.{0}} (u : S ⟶ T) [IsIso u]

end Strict


theorem _root_.WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_trans_id (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f F (𝟙 _)) ≫
      DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived g ((FiniteFields.Etale.smallEtalePullback f).obj F) (𝟙 _)) =
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived (g ≫ f) F
      ((FiniteFields.Etale.smallEtalePullbackComp g f).hom.app F)) := by
  have h₁ := WeilConjectures.CurveTrace.Godement.pullbackCoefficient_sections_derived_square f F (𝟙 _)
  have h₂ := WeilConjectures.CurveTrace.Godement.pullbackCoefficient_sections_derived_square g ((FiniteFields.Etale.smallEtalePullback f).obj F) (𝟙 _)
  have h₃ := WeilConjectures.CurveTrace.Godement.pullbackCoefficient_sections_derived_square (g ≫ f) F
    ((FiniteFields.Etale.smallEtalePullbackComp g f).hom.app F)
  have hs := WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_trans_Q f g F
  apply (cancel_mono (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso W
    ((FiniteFields.Etale.smallEtalePullback g).obj ((FiniteFields.Etale.smallEtalePullback f).obj F))).hom).1
  rw [Category.assoc, h₂, reassoc_of% h₁, hs]
  exact h₃.symm


theorem _root_.WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_trans (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y)
    {H : FiniteFields.Etale.SmallEtaleAbelianSheaf X} {K : FiniteFields.Etale.SmallEtaleAbelianSheaf W}
    (a : (FiniteFields.Etale.smallEtalePullback f).obj F ⟶ H) (b : (FiniteFields.Etale.smallEtalePullback g).obj H ⟶ K) :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f F a) ≫
      DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived g H b) =
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived (g ≫ f) F
      ((FiniteFields.Etale.smallEtalePullbackComp g f).hom.app F ≫ (FiniteFields.Etale.smallEtalePullback g).map a ≫ b)) := by
  have hid : WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.map
      (DerivedCategory.Plus.Q.map (WeilConjectures.CurveTrace.Godement.Normalized.singleCoefficientMap W (𝟙 K))) = 𝟙 _ := by
    have h1 : WeilConjectures.CurveTrace.Godement.Normalized.singleCoefficientMap W (𝟙 K) = 𝟙 _ := by
      apply ObjectProperty.hom_ext
      exact (CochainComplex.singleFunctor (FiniteFields.Etale.SmallEtaleAbelianSheaf W) 0).map_id K
    rw [h1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have hn := WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_naturality g a (𝟙 K) ((FiniteFields.Etale.smallEtalePullback g).map a ≫ b) b
    (by rw [Category.comp_id])
  rw [hid, CategoryTheory.Functor.map_id, Category.comp_id] at hn
  have ha := WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_comp f F (𝟙 _) a
  have hb := WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_comp g ((FiniteFields.Etale.smallEtalePullback f).obj F) (𝟙 _)
    ((FiniteFields.Etale.smallEtalePullback g).map a ≫ b)
  have hc := WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_comp (g ≫ f) F ((FiniteFields.Etale.smallEtalePullbackComp g f).hom.app F)
    ((FiniteFields.Etale.smallEtalePullback g).map a ≫ b)
  rw [Category.id_comp] at ha hb
  rw [← ha, CategoryTheory.Functor.map_comp, Category.assoc, hn, ← hb, CategoryTheory.Functor.map_comp,
    ← Category.assoc, WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_trans_id, ← CategoryTheory.Functor.map_comp, hc]

end WeilConjectures.CurveTrace.Godement

end


