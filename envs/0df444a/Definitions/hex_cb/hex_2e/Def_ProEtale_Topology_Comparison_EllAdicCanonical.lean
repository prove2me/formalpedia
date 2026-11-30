-- Prove2me | Definitions.hex_cb.hex_2e.Def_ProEtale_Topology_Comparison_EllAdicCanonical
-- name    : ProEtale_Topology_Comparison_EllAdicCanonical
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T19:13:35.216551+00:00
-- url     : https://prove2.me/theorems/cb2e48c3-ab27-5838-9fa4-23b2452bf73f
-- title:
--   Identification of the canonical constant-sheaf comparison maps of the ℓ-adic comparison with the pro-étale comparison isomorphisms
-- statement:
--   Let $X$ be a scheme, let $\nu^{*}$ denote pullback of sheaves from the small étale site to the pro-étale site $X_{\mathrm{pro\acute et}}$, with right adjoint $\nu_*$, and for an abelian group $M$ let $\underline{M}_{\mathrm{\acute et}}$, $\underline{M}_{\mathrm{pro\acute et}}$ be the constant sheaves. The shared definitions of the $\ell$-adic comparison (namespace `EllAdicEtaleComparison`) contain two canonical morphisms built purely from adjunctions:
--   - $\underline{M}_{\mathrm{pro\acute et}} \to \nu^{*}\underline{M}_{\mathrm{\acute et}}$, the transpose of the composite of the unit of the étale constant-sheaf adjunction with the global sections of the unit of $\nu^{*} \dashv \nu_{*}$;
--   - for a discrete topological abelian group $M$, $\nu^{*}\underline{M}_{\mathrm{\acute et}} \to \mathcal{C}(-,M)$, the double transpose (along $\nu^*\dashv\nu_*$ and the étale constant-sheaf adjunction) of the map $M \to C(|X|,M)$ sending $m$ to the constant function; here $\mathcal{C}(-,M)(U) = C(|U|,M)$.
--
--   Principal results:
--   1. A mate-calculus lemma: for adjunctions $L_1 \dashv R_1$, $L_2 \dashv R_2$ between categories $\mathcal C$ and $\mathcal D$, a natural transformation $\beta\colon R_1 \to R_2$ with conjugate $\beta^{\vee}\colon L_2 \to L_1$, and $g\colon X \to R_1 Y$, one has $\beta^{\vee}_X \circ$ (transpose of $g$ under the first adjunction) $=$ transpose of $\beta_Y \circ g$ under the second adjunction.
--   2. For discrete $M$, the canonical map $\nu^{*}\underline{M}_{\mathrm{\acute et}} \to \mathcal{C}(-,M)$ equals the comparison isomorphism $\nu^{*}\underline{M}_{\mathrm{\acute et}} \cong \mathcal{C}(-,M)$ constructed in the pro-étale development.
--   3. For every abelian group $M$, the canonical map $\underline{M}_{\mathrm{pro\acute et}} \to \nu^{*}\underline{M}_{\mathrm{\acute et}}$ equals the inverse of the comparison isomorphism $\nu^{*}\underline{M}_{\mathrm{\acute et}} \cong \underline{M}_{\mathrm{pro\acute et}}$.
--   4. Consequently both canonical maps are isomorphisms.
--
--   These agreement statements connect the self-contained definitions of the comparison statement with this development; they are used to prove that the étale-to-pro-étale comparison map with $\mathbb{Z}/\ell^n$-coefficients is bijective (Bhatt–Scholze, Corollary 5.1.6) and the comparison of $\ell$-adic cohomology with inverse limits, which are stated as separate theorems.
--
--   **Formalization Note** The scheme is `X : Scheme.{u}` and sheaves take values in `Ab.{u + 1}`; the discrete group satisfies `M : Type` with topological group and `DiscreteTopology` instances, and in item 3 `M : AddCommGrpCat.{u + 1}`. The lemmas are `conjugateEquiv_symm_app_comp_homEquiv_symm`, `AlgebraicGeometry.Scheme.ProEt.pullbackConstantToTopological_eq` (equal to `(sheafPullbackConstantTopologicalIso X M).hom`) and `ProEt.pullbackConstantComparison_eq` (equal to `(sheafPullbackConstantIso X M).inv`), plus two `IsIso` instances for `EllAdicEtaleComparison.pullbackConstantToTopological` and `EllAdicEtaleComparison.pullbackConstantComparison`. The comparison theorems themselves are not in this file.
-- source:
--   B. Bhatt, P. Scholze, The pro-étale topology for schemes, https://arxiv.org/abs/1309.1198 (v2, 17 Dec 2014); cited in the code: Bhatt–Scholze, Corollary 5.1.6. Lean source: idealson-nexources/proetale (fork of chrisflav/proetale by C. Merten, J. Jiang and contributors, Apache-2.0), commit 2983805, file Proetale/Topology/Comparison/EllAdicCanonical.lean (declarations needed by the transplanted proofs, unused ones removed).

/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Pi
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import Mathlib.AlgebraicGeometry.Cover.Sigma
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
import Mathlib.AlgebraicGeometry.Sites.Pretopology
import Mathlib.AlgebraicGeometry.Sites.Small
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Extensive
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesProduct
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Presentation
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.MorphismProperty.OfObjectProperty
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Ind
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Presentable.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.CoproductSheafCondition
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.Finite
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.CategoryTheory.Sites.Hypercover.Saturate
import Mathlib.CategoryTheory.Sites.Hypercover.SheafOfTypes
import Mathlib.CategoryTheory.Sites.Hypercover.Zero
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.MorphismProperty
import Mathlib.CategoryTheory.Sites.Precoverage.Generates
import Mathlib.CategoryTheory.Sites.Precoverage.Subsheaf
import Mathlib.CategoryTheory.Sites.Preserves
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.Sieves
import Mathlib.CategoryTheory.Sites.Subcanonical
import Mathlib.CategoryTheory.WithTerminal.Cone
import Mathlib.CategoryTheory.WithTerminal.Lemmas
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.Logic.Function.Basic
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Finite
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.Pure
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.LocalIso
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.OpenImmersion
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.RingTheory.RingHomProperties
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.Algebraize
import Mathlib.Tactic.DepRewrite
import Mathlib.Topology.Category.Profinite.Basic
import Mathlib.Topology.Category.Stonean.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.DiscreteQuotient
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Inseparable
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Sets.CompactOpenCovered
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sober
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.Spectral.Hom
import Mathlib.Topology.Spectral.Prespectral
import Definitions.hex_85.hex_b2.Def_ProEtale_Comparator_Definitions
import Definitions.hex_11.hex_bd.Def_ProEtale_Comparator_Lib
import Definitions.hex_43.hex_d3.Def_ProEtale_Algebra_Bijective
import Definitions.hex_0d.hex_9c.Def_ProEtale_Algebra_Contraction_Covers
import Definitions.hex_d7.hex_04.Def_ProEtale_Algebra_Etale
import Definitions.hex_ad.hex_20.Def_ProEtale_Algebra_Etale_Lib
import Definitions.hex_20.hex_66.Def_ProEtale_Algebra_FaithfullyFlat
import Definitions.hex_9c.hex_89.Def_ProEtale_Algebra_FaithfullyFlat_Lib
import Definitions.hex_96.hex_6f.Def_ProEtale_Algebra_HenselianLocalRing
import Definitions.hex_da.hex_28.Def_ProEtale_Algebra_IdentifiesLocalRings
import Definitions.hex_21.hex_42.Def_ProEtale_Algebra_Ind
import Definitions.hex_cb.hex_bd.Def_ProEtale_Algebra_IndBijectiveOnStalks
import Definitions.hex_e1.hex_39.Def_ProEtale_Algebra_IndEtale
import Definitions.hex_7c.hex_86.Def_ProEtale_Algebra_IndEtale_Lib
import Definitions.hex_c9.hex_bc.Def_ProEtale_Algebra_IndWeaklyEtale
import Definitions.hex_09.hex_d5.Def_ProEtale_Algebra_IndWeaklyEtale_Lib
import Definitions.hex_0f.hex_c9.Def_ProEtale_Algebra_IndZariski
import Definitions.hex_2c.hex_68.Def_ProEtale_Algebra_IntegralLocal
import Definitions.hex_3d.hex_74.Def_ProEtale_Algebra_LocalIso
import Definitions.hex_2f.hex_a5.Def_ProEtale_Algebra_LocalizationColimit
import Definitions.hex_69.hex_b0.Def_ProEtale_Algebra_ProEtaleContraction
import Definitions.hex_3f.hex_e3.Def_ProEtale_Algebra_PullbackProfinite
import Definitions.hex_bf.hex_f6.Def_ProEtale_Algebra_RetractionsStrictlyHenselian
import Definitions.hex_6f.hex_92.Def_ProEtale_Algebra_StalkAlgebraic
import Definitions.hex_be.hex_f1.Def_ProEtale_Algebra_StalkIso
import Definitions.hex_03.hex_2f.Def_ProEtale_Algebra_WContractible
import Definitions.hex_6a.hex_e5.Def_ProEtale_Algebra_WContractible_Lib
import Definitions.hex_1e.hex_7e.Def_ProEtale_Algebra_WLocal
import Definitions.hex_82.hex_84.Def_ProEtale_Algebra_WLocal_Lib
import Definitions.hex_46.hex_93.Def_ProEtale_Algebra_WLocalization_Basic
import Definitions.hex_c8.hex_77.Def_ProEtale_Algebra_WLocalization_Ideal
import Definitions.hex_a3.hex_aa.Def_ProEtale_Algebra_WStrictLocalization
import Definitions.hex_ac.hex_ec.Def_ProEtale_Algebra_WeakDimension
import Definitions.hex_f0.hex_6b.Def_ProEtale_Algebra_WeaklyEtale
import Definitions.hex_29.hex_dd.Def_ProEtale_Algebra_WeaklyEtale_Lib
import Definitions.hex_66.hex_0a.Def_ProEtale_Algebra_WeaklyEtaleField
import Definitions.hex_76.hex_8a.Def_ProEtale_Algebra_WeaklyEtaleIndEtale
import Definitions.hex_ba.hex_ea.Def_ProEtale_FiniteFields_Etale_AlgebraicHenselization
import Definitions.hex_ca.hex_ae.Def_ProEtale_FiniteFields_Etale_IndEtale
import Definitions.hex_a2.hex_ae.Def_ProEtale_FiniteFields_Etale_IndEtaleStructural
import Definitions.hex_4d.hex_1b.Def_ProEtale_FromPi1_Etale
import Definitions.hex_37.hex_a0.Def_ProEtale_Mathlib_Algebra_Algebra_Pi
import Definitions.hex_2a.hex_20.Def_ProEtale_Mathlib_Algebra_Category_AlgCat_FilteredColimits
import Definitions.hex_73.hex_35.Def_ProEtale_Mathlib_Algebra_Category_CommAlgCat_Limits
import Definitions.hex_41.hex_4f.Def_ProEtale_Mathlib_Algebra_Category_CommAlgCat_Limits_Lib
import Definitions.hex_f0.hex_e6.Def_ProEtale_Mathlib_Algebra_GroupWithZero_NonZeroDivisors
import Definitions.hex_1b.hex_14.Def_ProEtale_Mathlib_Algebra_Homology_DerivedCategory_Ext_Product
import Definitions.hex_c6.hex_0c.Def_ProEtale_Mathlib_Algebra_Homology_DerivedCategory_Ext_SequentialLimit
import Definitions.hex_f5.hex_8b.Def_ProEtale_Mathlib_Algebra_Homology_ShortComplex_Exact
import Definitions.hex_ac.hex_3f.Def_ProEtale_Mathlib_AlgebraicGeometry_AffineTransitionLimit
import Definitions.hex_7f.hex_88.Def_ProEtale_Mathlib_AlgebraicGeometry_Cover_MorphismProperty
import Definitions.hex_b0.hex_4f.Def_ProEtale_Mathlib_AlgebraicGeometry_Extensive
import Definitions.hex_35.hex_6b.Def_ProEtale_Mathlib_AlgebraicGeometry_Morphisms_UnderlyingMap
import Definitions.hex_b5.hex_8e.Def_ProEtale_Mathlib_AlgebraicGeometry_Sites_AffineEtale
import Definitions.hex_6d.hex_18.Def_ProEtale_Mathlib_AlgebraicGeometry_Sites_AffineRefinement
import Definitions.hex_63.hex_59.Def_ProEtale_Mathlib_AlgebraicGeometry_Sites_EtaleCohomology
import Definitions.hex_74.hex_d4.Def_ProEtale_Mathlib_AlgebraicGeometry_Sites_EtaleCohomology_Lib
import Definitions.hex_6e.hex_d2.Def_ProEtale_Mathlib_AlgebraicGeometry_Sites_Small
import Definitions.hex_04.hex_69.Def_ProEtale_Mathlib_CategoryTheory_Abelian_SequentialSystem
import Definitions.hex_46.hex_88.Def_ProEtale_Mathlib_CategoryTheory_Abelian_SequentialSystem_Lib
import Definitions.hex_0f.hex_35.Def_ProEtale_Mathlib_CategoryTheory_Comma_ArrowRefinement
import Definitions.hex_f3.hex_79.Def_ProEtale_Mathlib_CategoryTheory_Comma_StructuredArrow_Basic
import Definitions.hex_30.hex_dd.Def_ProEtale_Mathlib_CategoryTheory_Limits_Comma
import Definitions.hex_ba.hex_1a.Def_ProEtale_Mathlib_CategoryTheory_Limits_FilteredColimitCommutesProduct
import Definitions.hex_5b.hex_6c.Def_ProEtale_Mathlib_CategoryTheory_Limits_MorphismProperty
import Definitions.hex_cb.hex_5d.Def_ProEtale_Mathlib_CategoryTheory_Limits_Preserves_Shapes_Zero
import Definitions.hex_2e.hex_13.Def_ProEtale_Mathlib_CategoryTheory_Limits_Shapes_FiniteLimits
import Definitions.hex_39.hex_e4.Def_ProEtale_Mathlib_CategoryTheory_Limits_Shapes_WidePullbacks
import Definitions.hex_68.hex_68.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Basic
import Definitions.hex_3a.hex_85.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Comma
import Definitions.hex_b0.hex_ed.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Comma_Lib
import Definitions.hex_dc.hex_f5.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Composition
import Definitions.hex_16.hex_4b.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Ind
import Definitions.hex_89.hex_35.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Ind_Lib
import Definitions.hex_6d.hex_ce.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_IndSpreads
import Definitions.hex_83.hex_79.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Limits
import Definitions.hex_ee.hex_9a.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_OfObjectProperty
import Definitions.hex_8e.hex_08.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_OfObjectProperty_Lib
import Definitions.hex_9f.hex_2b.Def_ProEtale_Mathlib_CategoryTheory_ObjectProperty_FiniteProducts
import Definitions.hex_cf.hex_fa.Def_ProEtale_Mathlib_CategoryTheory_Sites_DenseSubsite_Basic
import Definitions.hex_37.hex_8b.Def_ProEtale_Mathlib_CategoryTheory_Sites_Finite
import Definitions.hex_db.hex_a0.Def_ProEtale_Mathlib_CategoryTheory_Sites_Grothendieck
import Definitions.hex_ef.hex_cb.Def_ProEtale_Mathlib_CategoryTheory_Sites_MorphismProperty
import Definitions.hex_44.hex_aa.Def_ProEtale_Mathlib_CategoryTheory_Sites_Pullback
import Definitions.hex_39.hex_ae.Def_ProEtale_Mathlib_CategoryTheory_Sites_SheafCohomology_CechResolution
import Definitions.hex_a2.hex_d6.Def_ProEtale_Mathlib_CategoryTheory_Sites_SheafCohomology_FreeAbelianSheaf
import Definitions.hex_1a.hex_c4.Def_ProEtale_Mathlib_CategoryTheory_Sites_SheafCohomology_LocallyVanish
import Definitions.hex_6f.hex_fb.Def_ProEtale_Mathlib_CategoryTheory_Sites_Sheafification
import Definitions.hex_cf.hex_e3.Def_ProEtale_Mathlib_CategoryTheory_Sites_Sieves
import Definitions.hex_4c.hex_f8.Def_ProEtale_Mathlib_FieldTheory_IsSepClosed
import Definitions.hex_91.hex_c5.Def_ProEtale_Mathlib_Logic_Function_Basic
import Definitions.hex_58.hex_7f.Def_ProEtale_Mathlib_Order_BooleanAlgebra_Set
import Definitions.hex_c3.hex_5c.Def_ProEtale_Mathlib_RingTheory_Etale_Field
import Definitions.hex_ee.hex_9a.Def_ProEtale_Mathlib_RingTheory_Etale_Henselian
import Definitions.hex_b7.hex_54.Def_ProEtale_Mathlib_RingTheory_Etale_Prod
import Definitions.hex_12.hex_15.Def_ProEtale_Mathlib_RingTheory_Flat_FaithfullyFlat_Basic
import Definitions.hex_cb.hex_eb.Def_ProEtale_Mathlib_RingTheory_Henselian
import Definitions.hex_ed.hex_53.Def_ProEtale_Mathlib_RingTheory_Henselian_Lib
import Definitions.hex_79.hex_93.Def_ProEtale_Mathlib_RingTheory_Ideal_GoingDown
import Definitions.hex_c3.hex_f3.Def_ProEtale_Mathlib_RingTheory_Ideal_Pure
import Definitions.hex_15.hex_c6.Def_ProEtale_Mathlib_RingTheory_Idempotents
import Definitions.hex_38.hex_1c.Def_ProEtale_Mathlib_RingTheory_IntegralClosure_IntegrallyClosed
import Definitions.hex_8e.hex_18.Def_ProEtale_Mathlib_RingTheory_LocalRing_RingHom_Basic
import Definitions.hex_79.hex_94.Def_ProEtale_Mathlib_RingTheory_Localization_Pi
import Definitions.hex_38.hex_b1.Def_ProEtale_Mathlib_RingTheory_RingHom_Etale
import Definitions.hex_24.hex_bc.Def_ProEtale_Mathlib_RingTheory_Spectrum_Prime_Localization
import Definitions.hex_18.hex_6d.Def_ProEtale_Mathlib_RingTheory_Spectrum_Prime_RingHom
import Definitions.hex_06.hex_59.Def_ProEtale_Mathlib_RingTheory_Spectrum_Prime_Topology
import Definitions.hex_7b.hex_c4.Def_ProEtale_Mathlib_RingTheory_TensorProduct_Maps
import Definitions.hex_6a.hex_87.Def_ProEtale_Mathlib_RingTheory_WeaklyEtale_Localization
import Definitions.hex_84.hex_0f.Def_ProEtale_Mathlib_Topology_Category_TopCat_Limits_Pullbacks
import Definitions.hex_87.hex_41.Def_ProEtale_Mathlib_Topology_Connected_TotallyDisconnected
import Definitions.hex_90.hex_e5.Def_ProEtale_Mathlib_Topology_Constructions
import Definitions.hex_fd.hex_10.Def_ProEtale_Mathlib_Topology_Inseparable
import Definitions.hex_0f.hex_74.Def_ProEtale_Mathlib_Topology_JacobsonSpace
import Definitions.hex_59.hex_f3.Def_ProEtale_Mathlib_Topology_QuasiSeparated
import Definitions.hex_8b.hex_8d.Def_ProEtale_Mathlib_Topology_Separation_Basic
import Definitions.hex_e0.hex_8f.Def_ProEtale_Mathlib_Topology_Separation_Hausdorff
import Definitions.hex_d0.hex_68.Def_ProEtale_Mathlib_Topology_Sober
import Definitions.hex_f1.hex_d4.Def_ProEtale_Mathlib_Topology_Spectral_Basic
import Definitions.hex_ea.hex_25.Def_ProEtale_Mathlib_Topology_Spectral_ConstructibleTopology
import Definitions.hex_bb.hex_fc.Def_ProEtale_Mathlib_Topology_Spectral_Prespectral
import Definitions.hex_84.hex_41.Def_ProEtale_Morphisms_ProAffineEtale
import Definitions.hex_03.hex_ec.Def_ProEtale_Morphisms_ProAffineEtale_Lib
import Definitions.hex_d0.hex_64.Def_ProEtale_Morphisms_WeaklyEtale
import Definitions.hex_bb.hex_20.Def_ProEtale_Morphisms_WeaklyEtale_Lib
import Definitions.hex_dc.hex_31.Def_ProEtale_Pro_Basic
import Definitions.hex_5e.hex_c5.Def_ProEtale_Pro_Basic_Lib
import Definitions.hex_a2.hex_c0.Def_ProEtale_Pro_Generating
import Definitions.hex_f0.hex_17.Def_ProEtale_Pro_PresheafColimit
import Definitions.hex_b0.hex_98.Def_ProEtale_Topology_Coherent_Affine
import Definitions.hex_17.hex_51.Def_ProEtale_Topology_Coherent_Etale
import Definitions.hex_7f.hex_c1.Def_ProEtale_Topology_Comparison_Acyclicity
import Definitions.hex_a3.hex_46.Def_ProEtale_Topology_Comparison_Affine
import Definitions.hex_e6.hex_b4.Def_ProEtale_Topology_Comparison_Affine_Lib
import Definitions.hex_a0.hex_ee.Def_ProEtale_Topology_Comparison_CechColimit
import Definitions.hex_63.hex_5c.Def_ProEtale_Topology_Comparison_CohomologyComparison
import Definitions.hex_1f.hex_4d.Def_ProEtale_Topology_Comparison_CohomologyComparison_Lib
import Definitions.hex_44.hex_d9.Def_ProEtale_Topology_Comparison_ContinuousComparison
import Definitions.hex_d5.hex_d8.Def_ProEtale_Topology_Comparison_ContinuousComparison_Lib
import Definitions.hex_9f.hex_bb.Def_ProEtale_Topology_Comparison_EllAdicLimit
import Definitions.hex_5d.hex_35.Def_ProEtale_Topology_Comparison_FreeSheaf
import Definitions.hex_af.hex_bc.Def_ProEtale_Topology_Comparison_LimitComparison
import Definitions.hex_d9.hex_17.Def_ProEtale_Topology_Comparison_ProetConstantSheaf
import Definitions.hex_74.hex_da.Def_ProEtale_Topology_Comparison_RepleteExact
import Definitions.hex_40.hex_3c.Def_ProEtale_Topology_Comparison_RepleteExact_Lib
import Definitions.hex_aa.hex_62.Def_ProEtale_Topology_Comparison_SectionsColimit
import Definitions.hex_e2.hex_6f.Def_ProEtale_Topology_Comparison_WeaklyContractible
import Definitions.hex_56.hex_10.Def_ProEtale_Topology_Flat_QuasiCompactCover
import Definitions.hex_20.hex_a4.Def_ProEtale_Topology_LocalProperties
import Definitions.hex_e3.hex_1d.Def_ProEtale_Topology_Preliminaries_Profinite
import Definitions.hex_3c.hex_57.Def_ProEtale_Topology_Preliminaries_Pullback
import Definitions.hex_e9.hex_55.Def_ProEtale_Topology_Proetale_Basic
import Definitions.hex_cf.hex_f4.Def_ProEtale_Topology_Proetale_Sheafification
import Definitions.hex_ba.hex_fd.Def_ProEtale_Topology_Proetale_Sheafification_Lib
import Definitions.hex_10.hex_0b.Def_ProEtale_Topology_SpectralSpace_ConnectedComponent
import Definitions.hex_bb.hex_2f.Def_ProEtale_Topology_SpectralSpace_Constructible
import Definitions.hex_ea.hex_5d.Def_ProEtale_Topology_SpectralSpace_WLocal_Basic
import Definitions.hex_05.hex_dd.Def_ProEtale_Topology_SpectralSpace_WLocal_Basic_Lib
import Definitions.hex_5c.hex_a4.Def_ProEtale_Topology_SpectralSpace_WLocal_ClosedPoints
import Definitions.hex_92.hex_93.Def_ProEtale_Topology_SpectralSpace_WLocal_ConnectedComponents
import Definitions.hex_0c.hex_59.Def_ProEtale_Topology_SpectralSpace_WLocal_Pullback

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option relaxedAutoImplicit false
/-!
# The canonical comparison maps between `ℓ`-adic and étale cohomology

This file proves the theorems of the comparator challenge (`Comparator/Challenge.lean`)
about the canonical comparison maps constructed in the mathlib-only shared definitions
file `Comparator/Definitions.lean` (namespace `EllAdicEtaleComparison`):

- `AlgebraicGeometry.Scheme.ProEt.bijective_etaleToProetaleCohomology`: the canonical
  comparison map from étale to pro-étale cohomology with `ℤ/ℓⁿℤ`-coefficients is
  bijective in every degree (BS, Corollary 5.1.6).
- `AlgebraicGeometry.Scheme.ProEt.bijective_ellAdicCohomologyToLimit_of_finite`: the
  canonical map from `ℓ`-adic cohomology to the inverse limit of the pro-étale
  cohomology groups of `ℤ/ℓⁿℤ` is bijective in degree `i + 1` whenever the étale
  cohomology groups `Hⁱ(X_ét, ℤ/ℓⁿℤ)` are finite.
- `AlgebraicGeometry.Scheme.ProEt.existsUnique_ellAdicCohomology_addEquiv_limit_of_finite`:
  consequently there is a unique additive equivalence between `ℓ`-adic cohomology and
  the inverse limit of the étale cohomology groups compatible with the two canonical
  maps.

The definitions in `EllAdicEtaleComparison` are definitionally equal to the
corresponding constructions of this repository (`toProEtale`, `ProEt.sheafPullback`,
`ProEt.topologicalSheafLifted`, ...); the two agreement lemmas
`pullbackConstantToTopological_eq` and `pullbackConstantComparison_eq` identify the
adjunction-theoretic canonical constant sheaf comparisons of `Definitions.lean` with
the isomorphisms `ProEt.sheafPullbackConstantTopologicalIso` and
`ProEt.sheafPullbackConstantIso` of this repository. Everything else is assembled from
`ProEt.mapExt_bijective_sheafPullback` (étale/pro-étale comparison),
`ellAdicSheafLimitIso` (the `ℓ`-adic sheaf as a limit) and the canonical-map limit
comparison `ProEt.bijective_extLimitToLimit_of_isMittagLeffler`
(`Proetale/Topology/Comparison/LimitComparison.lean`).
-/

universe u

open CategoryTheory Limits Opposite Abelian

section Mates

variable {C : Type*} [Category C] {D : Type*} [Category D]
  {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}

/-- Conjugation intertwines the hom-set transposes of two adjunctions: precomposition
with the conjugate of `β` transposes to postcomposition with `β`. -/
lemma conjugateEquiv_symm_app_comp_homEquiv_symm (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (β : R₁ ⟶ R₂) {X : C} {Y : D} (g : X ⟶ R₁.obj Y) :
    ((conjugateEquiv adj₁ adj₂).symm β).app X ≫ (adj₁.homEquiv X Y).symm g =
      (adj₂.homEquiv X Y).symm (g ≫ β.app Y) := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
    Category.assoc, conjugateEquiv_counit_symm adj₁ adj₂ β Y, ← Category.assoc,
    ← NatTrans.naturality, Category.assoc]

end Mates

namespace AlgebraicGeometry
namespace Scheme
namespace ProEt

variable (X : Scheme.{u})

/-! ### Agreement of the canonical constant sheaf comparisons -/

/-- The canonical morphism `EllAdicEtaleComparison.pullbackConstantToTopological` from
the pullback of the constant étale sheaf to the sheaf of continuous functions agrees
with the comparison isomorphism `ProEt.sheafPullbackConstantTopologicalIso`. -/
lemma pullbackConstantToTopological_eq (M : Type) [TopologicalSpace M] [AddCommGroup M]
    [IsTopologicalAddGroup M] [DiscreteTopology M] :
    EllAdicEtaleComparison.pullbackConstantToTopological X M =
      (sheafPullbackConstantTopologicalIso X M).hom := by
  -- Both sides are transposes of the "constants" map `M → C(X, M)`:
  -- `sheafPullbackConstantIso` is a conjugate isomorphism
  -- (`constantSheafCompSheafPullbackIso`, via `conjugateIsoEquiv` between the composed
  -- adjunction `(constantSheafAdj J).comp (sheafAdjunctionContinuous)` and
  -- `constantSheafAdj K`), so by the mate calculus
  -- (`conjugateEquiv_symm_app_comp_homEquiv_symm`) precomposing the transpose of the
  -- constants map under `constantSheafAdj K` with it yields the transpose under the
  -- composed adjunction, which is the double transpose defining
  -- `pullbackConstantToTopological`.
  have h := conjugateEquiv_symm_app_comp_homEquiv_symm
    (constantSheafAdj (ProEt.topology X) Ab.{u + 1} (isTerminalMkIdProEt X))
    ((constantSheafAdj X.smallEtaleTopology Ab.{u + 1} (isTerminalMkId X)).comp
      ((toProEtale X).sheafAdjunctionContinuous Ab.{u + 1} X.smallEtaleTopology
        (ProEt.topology X)))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _)).inv
    (X := AddCommGrpCat.of (ULift.{u + 1} M))
    (Y := topologicalSheafLifted X M)
    (g := AddCommGrpCat.ofHom
      { toFun := fun m ↦ ULift.up ⟨fun _ ↦ m.down, continuous_const⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl })
  simp only [NatIso.ofComponents_inv_app, Iso.refl_inv, Category.comp_id] at h
  rw [Adjunction.comp_homEquiv] at h
  simp only [Equiv.symm_trans_apply] at h
  have h1 : (sheafPullbackConstantTopologicalIso X M).hom =
      (sheafPullbackConstantIso X (AddCommGrpCat.of (ULift.{u + 1} M))).hom ≫
        constantToTopologicalSheafLifted X M := rfl
  rw [h1]
  exact h.symm

/-- The canonical morphism `EllAdicEtaleComparison.pullbackConstantComparison` from the
constant pro-étale sheaf to the pullback of the constant étale sheaf agrees with the
inverse of the comparison isomorphism `ProEt.sheafPullbackConstantIso`. -/
lemma pullbackConstantComparison_eq (M : AddCommGrpCat.{u + 1}) :
    EllAdicEtaleComparison.pullbackConstantComparison X M =
      (sheafPullbackConstantIso X M).inv := by
  -- The transpose of the conjugate isomorphism under `constantSheafAdj K` is the unit
  -- of the composed adjunction (`unit_conjugateEquiv_symm`), and `comp_unit_app`
  -- identifies the latter with the composite defining `pullbackConstantComparison`.
  have h := unit_conjugateEquiv_symm
    ((constantSheafAdj X.smallEtaleTopology Ab.{u + 1} (isTerminalMkId X)).comp
      ((toProEtale X).sheafAdjunctionContinuous Ab.{u + 1} X.smallEtaleTopology
        (ProEt.topology X)))
    (constantSheafAdj (ProEt.topology X) Ab.{u + 1} (isTerminalMkIdProEt X))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _)).hom M
  simp only [NatIso.ofComponents_hom_app, Iso.refl_hom] at h
  have h2 : (constantSheafAdj (ProEt.topology X) Ab.{u + 1}
      (isTerminalMkIdProEt X)).homEquiv M _
      (((conjugateEquiv ((constantSheafAdj X.smallEtaleTopology Ab.{u + 1}
        (isTerminalMkId X)).comp ((toProEtale X).sheafAdjunctionContinuous Ab.{u + 1}
          X.smallEtaleTopology (ProEt.topology X)))
        (constantSheafAdj (ProEt.topology X) Ab.{u + 1}
          (isTerminalMkIdProEt X))).symm
        (NatIso.ofComponents (fun _ ↦ Iso.refl _)).hom).app M) =
      ((constantSheafAdj X.smallEtaleTopology Ab.{u + 1} (isTerminalMkId X)).comp
        ((toProEtale X).sheafAdjunctionContinuous Ab.{u + 1} X.smallEtaleTopology
          (ProEt.topology X))).unit.app M := by
    rw [Adjunction.homEquiv_unit]
    exact h.symm
  have E : (sheafPullbackConstantIso X M).inv =
      ((constantSheafAdj (ProEt.topology X) Ab.{u + 1}
        (isTerminalMkIdProEt X)).homEquiv M _).symm
        (((constantSheafAdj X.smallEtaleTopology Ab.{u + 1} (isTerminalMkId X)).comp
          ((toProEtale X).sheafAdjunctionContinuous Ab.{u + 1} X.smallEtaleTopology
            (ProEt.topology X))).unit.app M) := by
    rw [← h2, Equiv.symm_apply_apply]
    rfl
  rw [E, Adjunction.comp_unit_app]
  rfl

instance inst_TopologyComparisonEllAdicCanonical_L146 (M : Type) [TopologicalSpace M] [AddCommGroup M] [IsTopologicalAddGroup M]
    [DiscreteTopology M] :
    IsIso (EllAdicEtaleComparison.pullbackConstantToTopological X M) := by
  rw [pullbackConstantToTopological_eq]
  infer_instance

instance inst_TopologyComparisonEllAdicCanonical_L152 (M : AddCommGrpCat.{u + 1}) :
    IsIso (EllAdicEtaleComparison.pullbackConstantComparison X M) := by
  rw [pullbackConstantComparison_eq]
  infer_instance

/-! ### The levelwise comparison of étale and pro-étale cohomology -/


/-! ### The canonical map from `ℓ`-adic cohomology to the limit -/

variable (ℓ : ℕ) [Fact ℓ.Prime]


/-! ### The unique compatible equivalence -/


end ProEt
end Scheme
end AlgebraicGeometry


