-- Prove2me | solution 1 for WeilConjectures.Etale.equiv0_pullbackH_cst
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:29.605395+00:00
-- url     : https://prove2.me/submissions/453d9549-b529-4c00-94d8-a7805a2d6910

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_49.hex_56.Def_WeilConjectures_Etale_GmPushforwardComparisonComplement
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Definitions.hex_46.hex_2f.Def_WeilConjectures_Etale_PullbackH0
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq
import Theorems.hex_ce.hex_2e.Thm_AlgebraicCurve_essFiniteType_functionField
import Theorems.hex_6f.hex_b6.Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_2a.hex_07.Thm_AlgebraicCurve_isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_c1.hex_9d.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_9b.hex_20.Thm_AlgebraicGeometry_isIntegral_of_smoothOfRelativeDimension_one_of_geometricallyIntegral
import Theorems.hex_9e.hex_89.Thm_WeilConjectures_Etale_equivZero_pullbackCoeff
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (A : Ab.{1})

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

theorem _root_.solution (e : (WeilConjectures.Etale.const Y A).H 0) (a : A)
    (he : Sheaf.H.equiv₀ _ terminalIsTerminal e = WeilConjectures.Etale.cst A (⊤_ _) a) :
    Sheaf.H.equiv₀ _ (WeilConjectures.Etale.termIsTerminal Y') (WeilConjectures.Etale.pullbackH g A 0 e) = WeilConjectures.Etale.cst A (WeilConjectures.Etale.termObj Y') a := by
  have hterm : IsTerminal ((FiniteFields.Etale.smallEtaleBaseChange g).obj (⊤_ FiniteFields.Etale.SmallEtaleSite Y)) :=
    terminalIsTerminal.isTerminalObj (FiniteFields.Etale.smallEtaleBaseChange g) _
  rw [WeilConjectures.Etale.pullbackH_eq_coeff, WeilConjectures.Etale.equivZero_pullbackCoeff g (WeilConjectures.Etale.betaConst g A) terminalIsTerminal
    (WeilConjectures.Etale.termIsTerminal Y') (hterm.from (WeilConjectures.Etale.termObj Y')) e, he]
  have hu : hterm.from (WeilConjectures.Etale.termObj Y') = terminal.from (WeilConjectures.Etale.termObj Y') ≫
      (PreservesTerminal.iso (FiniteFields.Etale.smallEtaleBaseChange g)).inv := hterm.hom_ext _ _
  have h1 := ConcreteCategory.congr_hom (WeilConjectures.Etale.betaConst_unit g A) a
  rw [ConcreteCategory.comp_apply, WeilConjectures.Etale.constAdj_homEquiv_apply, WeilConjectures.Etale.tsIso_app,
    ← Adjunction.homEquiv_id, WeilConjectures.Etale.constAdj_homEquiv_apply] at h1
  rw [hu, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  erw [h1]
  exact WeilConjectures.Etale.cst_map A _ a

end WeilConjectures.Etale

end

end
