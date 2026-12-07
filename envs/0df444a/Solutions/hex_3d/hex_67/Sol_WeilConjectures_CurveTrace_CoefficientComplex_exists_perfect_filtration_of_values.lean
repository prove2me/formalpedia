-- Prove2me | solution 1 for WeilConjectures.CurveTrace.CoefficientComplex.exists_perfect_filtration_of_values
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:54:37.249058+00:00
-- url     : https://prove2.me/submissions/267a010b-4381-4d66-816d-861439d20aab

import Mathlib
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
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
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Prod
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
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
import Definitions.hex_49.hex_5a.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiltrationModels
import Definitions.hex_52.hex_4b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexTriangles
import Definitions.hex_2d.hex_cb.Def_WeilConjectures_CurveTrace_PerfectShiftedComplex
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_94.hex_1a.Thm_AlgebraicCurve_Pic0_exists_jacobianPack_of_isAlgClosed
import Theorems.hex_f5.hex_76.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_charP
import Theorems.hex_6f.hex_ce.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_jacobianPack_of_natCast_ne_zero
import Theorems.hex_f1.hex_1c.Thm_AlgebraicCurve_Pic0_finite_and_card_torsion_le_of_natCast_ne_zero
import Theorems.hex_27.hex_22.Thm_AlgebraicCurve_Pic0_natCard_torsion_pow_eq_pow_two_mul_genusFF_mul_of_forall_pow_eq_self
import Theorems.hex_b8.hex_20.Thm_AlgebraicCurve_Pic0_natCard_torsion_prime_eq_pow_two_mul_genusFF_of_natCast_ne_zero
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq
import Theorems.hex_ce.hex_2e.Thm_AlgebraicCurve_essFiniteType_functionField
import Theorems.hex_6f.hex_b6.Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_2a.hex_07.Thm_AlgebraicCurve_isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_dd.hex_24.Thm_AlgebraicGeometry_IsProper_descendsAlong_surjective_inf_flat_inf_quasiCompact
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_e8.hex_cc.Thm_AlgebraicGeometry_exists_etale_isPullback_forall_existsUnique_comp_eq_of_isNilpotent
import Theorems.hex_08.hex_e2.Thm_AlgebraicGeometry_exists_fg_subalgebra_forall_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
import Theorems.hex_7f.hex_0a.Thm_AlgebraicGeometry_exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback
import Theorems.hex_f8.hex_f0.Thm_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation
import Theorems.hex_6f.hex_95.Thm_AlgebraicGeometry_exists_isClopen_preimage_eq_of_isProper_of_henselianLocalRing
import Theorems.hex_90.hex_09.Thm_AlgebraicGeometry_exists_isFinite_of_forall_isFinite_isPullback_of_isProper_of_isAdicComplete
import Theorems.hex_8d.hex_c5.Thm_AlgebraicGeometry_exists_section_of_isFinite_of_etale_of_isProper_of_henselianLocalRing_of_isNoetherianRing
import Theorems.hex_c1.hex_9d.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_38.hex_a3.Thm_AlgebraicGeometry_isAffine_of_isClosedImmersion_of_isNilpotent_ker
import Theorems.hex_ed.hex_3f.Thm_AlgebraicGeometry_isClosedImmersion_and_isProper_and_smooth_of_isPullback_specMap_of_surjective_of_isNilpotent_ker
import Theorems.hex_9b.hex_20.Thm_AlgebraicGeometry_isIntegral_of_smoothOfRelativeDimension_one_of_geometricallyIntegral
import Theorems.hex_17.hex_c4.Thm_AlgebraicGeometry_isIso_of_isIso_pullback_closedFibre_of_isFinite_of_etale_of_isProper
import Theorems.hex_07.hex_d1.Thm_AlgebraicGeometry_isOpenImmersion_and_isClosedImmersion_of_comp_eq_id
import Theorems.hex_4d.hex_95.Thm_HenselianLocalRing_existsUnique_isRoot_map_residue_eq_of_isRoot_of_derivative_ne_zero
import Theorems.hex_b6.hex_2e.Thm_HenselianLocalRing_exists_algHom_lift_of_isSmoothAt
import Theorems.hex_e2.hex_04.Thm_LinearIndependent_exists_det_submatrix_ne_zero
import Theorems.hex_3f.hex_d2.Thm_Module_Flat_exists_fg_subalgebra_flat_tensorProduct
import Theorems.hex_a5.hex_a9.Thm_Module_Flat_isOpen_setOf_flat_localization_atPrime
import Theorems.hex_7c.hex_2c.Thm_Module_Flat_of_forall_flat_quotient_pow_tensor_of_map_le_jacobson
import Theorems.hex_60.hex_8a.Thm_MvPolynomial_exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential
import Theorems.hex_d8.hex_2e.Thm_MvPowerSeries_isAdicComplete_maximalIdeal
import Theorems.hex_24.hex_f7.Thm_MvPowerSeries_mem_pow_span_X_of_coeff_eq_zero
import Theorems.hex_d5.hex_8f.Thm_WeilConjectures_CurveTrace_FiniteTorDevissage_exists_perfect_third_of_distinguished
set_option autoImplicit false

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open HomologicalComplex AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace.CoefficientComplex

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 300000

variable (X : Scheme.{0}) (n : ℕ)

variable (K : WeilConjectures.CurveTrace.CoefficientComplex.Category X n) (m : ℤ) [K.obj.IsStrictlyGE m]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

theorem _root_.WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationTriangle_distinguished :
    WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationTriangle X n K m ∈ distTriang (DerivedCategory (ModuleCat.{1} (ZMod n))) :=
  DerivedCategory.triangleOfSES_distinguished (WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltration_shortExact X n K m)


theorem _root_.WeilConjectures.CurveTrace.CoefficientComplex.exists_perfect_filtration_middle_triangle
    (P Q : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ)
    [∀ i, Module.Finite (ZMod n) (P.X i)] [∀ i, Module.Projective (ZMod n) (P.X i)]
    [∀ i, Module.Finite (ZMod n) (Q.X i)] [∀ i, Module.Projective (ZMod n) (Q.X i)]
    (hP : WeilConjectures.CurveTrace.IsBounded P) (hQ : WeilConjectures.CurveTrace.IsBounded Q)
    (eP : DerivedCategory.Q.obj P ≅ (WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationTriangle X n K m).invRotate.obj₁)
    (eQ : DerivedCategory.Q.obj Q ≅ (WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationTriangle X n K m).invRotate.obj₂) :
    ∃ T : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ,
      WeilConjectures.CurveTrace.IsBounded T ∧ (∀ i, Module.Finite (ZMod n) (T.X i)) ∧
        (∀ i, Module.Projective (ZMod n) (T.X i)) ∧
          (∀ a : ℤ, P.IsStrictlyGE (a + 1) → Q.IsStrictlyGE a → T.IsStrictlyGE a) ∧
          Nonempty (DerivedCategory.Q.obj T ≅ (WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationTriangle X n K m).invRotate.obj₃) :=
by
  exact WeilConjectures.CurveTrace.FiniteTorDevissage.exists_perfect_third_of_distinguished
    (K := P) (L := Q) hP hQ
    (WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationTriangle X n K m).invRotate
    (inv_rot_of_distTriang _ (WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationTriangle_distinguished X n K m)) eP eQ


theorem _root_.WeilConjectures.CurveTrace.CoefficientComplex.exists_perfect_filtration_middle
    (P Q : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ)
    [∀ i, Module.Finite (ZMod n) (P.X i)] [∀ i, Module.Projective (ZMod n) (P.X i)]
    [∀ i, Module.Finite (ZMod n) (Q.X i)] [∀ i, Module.Projective (ZMod n) (Q.X i)]
    (hP : WeilConjectures.CurveTrace.IsBounded P) (hQ : WeilConjectures.CurveTrace.IsBounded Q)
    (eP : DerivedCategory.Q.obj P ≅ (WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationTriangle X n K m).invRotate.obj₁)
    (eQ : DerivedCategory.Q.obj Q ≅ (WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationTriangle X n K m).invRotate.obj₂) :
    ∃ T : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ,
      WeilConjectures.CurveTrace.IsBounded T ∧ (∀ i, Module.Finite (ZMod n) (T.X i)) ∧
        (∀ i, Module.Projective (ZMod n) (T.X i)) ∧
          (∀ a : ℤ, P.IsStrictlyGE (a + 1) → Q.IsStrictlyGE a → T.IsStrictlyGE a) ∧
          Nonempty (DerivedCategory.Q.obj T ≅ (WeilConjectures.CurveTrace.CoefficientComplex.derivedFunctor X n).obj K) := by
  obtain ⟨T, hb, hf, hp, hge, ⟨e⟩⟩ :=
    WeilConjectures.CurveTrace.CoefficientComplex.exists_perfect_filtration_middle_triangle X n K m P Q hP hQ eP eQ
  exact ⟨T, hb, hf, hp, hge, ⟨e ≪≫ WeilConjectures.CurveTrace.CoefficientComplex.filtrationMiddleIso X n K m⟩⟩

end WeilConjectures.CurveTrace.CoefficientComplex

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R] (C : CochainComplex (ModuleCat R) ℤ) (s : ℤ)

theorem _root_.WeilConjectures.CurveTrace.shiftedComplex_bounded (hC : WeilConjectures.CurveTrace.IsBounded C) : WeilConjectures.CurveTrace.IsBounded (C⟦s⟧) := by
  classical
  obtain ⟨S, hS⟩ := hC
  refine ⟨S.image (fun r => r - s), fun q hq => ?_⟩
  have hqs : q + s ∉ S := by
    intro h
    exact hq (Finset.mem_image.mpr ⟨q + s, h, by omega⟩)
  have := hS (q + s) hqs
  exact (WeilConjectures.CurveTrace.shiftedModuleXEquiv C s q).toEquiv.subsingleton

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open HomologicalComplex AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace.CoefficientComplex

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000

variable (X : Scheme.{0}) (n : ℕ) (K : WeilConjectures.CurveTrace.CoefficientComplex.Category X n) (m : ℤ)
  [K.obj.IsStrictlyGE m]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

theorem _root_.solution
    (P Q : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ)
    [∀ i, Module.Finite (ZMod n) (P.X i)] [∀ i, Module.Projective (ZMod n) (P.X i)]
    [∀ i, Module.Finite (ZMod n) (Q.X i)] [∀ i, Module.Projective (ZMod n) (Q.X i)]
    (hP : WeilConjectures.CurveTrace.IsBounded P) (hQ : WeilConjectures.CurveTrace.IsBounded Q)
    (eP : DerivedCategory.Q.obj P ≅ (WeilConjectures.CurveTrace.CoefficientComplex.derivedFunctor X n).obj (WeilConjectures.CurveTrace.CoefficientComplex.bottomObject X n K m))
    (eQ : DerivedCategory.Q.obj Q ≅ (WeilConjectures.CurveTrace.CoefficientComplex.derivedFunctor X n).obj (WeilConjectures.CurveTrace.CoefficientComplex.nextObject X n K m)) :
    ∃ T : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ,
      WeilConjectures.CurveTrace.IsBounded T ∧ (∀ i, Module.Finite (ZMod n) (T.X i)) ∧
        (∀ i, Module.Projective (ZMod n) (T.X i)) ∧
          (P.IsStrictlyGE m → Q.IsStrictlyGE (m + 1) → T.IsStrictlyGE m) ∧
          Nonempty (DerivedCategory.Q.obj T ≅ (WeilConjectures.CurveTrace.CoefficientComplex.derivedFunctor X n).obj K) := by
  letI : ∀ i, Module.Finite (ZMod n) ((P⟦(-1 : ℤ)⟧).X i) :=
    WeilConjectures.CurveTrace.shiftedComplex_finite P (-1)
  letI : ∀ i, Module.Projective (ZMod n) ((P⟦(-1 : ℤ)⟧).X i) :=
    WeilConjectures.CurveTrace.shiftedComplex_projective P (-1)
  obtain ⟨T, hb, hf, hp, hge, e⟩ := WeilConjectures.CurveTrace.CoefficientComplex.exists_perfect_filtration_middle X n K m (P⟦(-1 : ℤ)⟧) Q
    (WeilConjectures.CurveTrace.shiftedComplex_bounded P (-1) hP) hQ
    ((DerivedCategory.Q.commShiftIso (-1 : ℤ)).app P ≪≫
      (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{1} (ZMod n))) (-1 : ℤ)).mapIso eP ≪≫
      (WeilConjectures.CurveTrace.CoefficientComplex.filtrationBottomValueIso X n K m).symm)
    (eQ ≪≫ (WeilConjectures.CurveTrace.CoefficientComplex.filtrationNextValueIso X n K m).symm)
  refine ⟨T, hb, hf, hp, fun _ _ => ?_, e⟩
  have : (P⟦(-1 : ℤ)⟧).IsStrictlyGE (m + 1) :=
    CochainComplex.isStrictlyGE_shift P m (-1) (m + 1) (by omega)
  have : Q.IsStrictlyGE m := Q.isStrictlyGE_of_ge m (m + 1) (by omega)
  exact hge m inferInstance inferInstance

end WeilConjectures.CurveTrace.CoefficientComplex

end

end
