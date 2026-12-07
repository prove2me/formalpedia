-- Prove2me | solution 1 for WeilConjectures.Etale.exists_equiv0_eq_cst
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:29.551977+00:00
-- url     : https://prove2.me/submissions/eafe61dc-34da-4833-8b4b-318f7fa46cfc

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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_e6.hex_78.Def_WeilConjectures_Betti_Artin_LocConst
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_2e.hex_21.Def_WeilConjectures_Etale_PullbackDeg0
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
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (A : Ab.{1})


lemma _root_.WeilConjectures.Etale.equiv₀_of {X : Scheme.{0}} {T : FiniteFields.Etale.SmallEtaleSite X} (hT : IsTerminal T)
    (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (e : F.H 0) :
    Sheaf.H.equiv₀ F hT e = F.obj.map (terminal.from T).op (Sheaf.H.equiv₀ F terminalIsTerminal e) := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 e
  rw [WeilConjectures.Etale.equiv₀_mk₀, WeilConjectures.Etale.equiv₀_mk₀, WeilConjectures.Etale.constAdj_homEquiv_of hT]
  rfl

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

theorem _root_.solution {X : Scheme.{0}} [PreconnectedSpace X] (e : (WeilConjectures.Etale.const X A).H 0) :
    ∃ a, Sheaf.H.equiv₀ _ terminalIsTerminal e = WeilConjectures.Etale.cst A (⊤_ _) a := by
  set s := Sheaf.H.equiv₀ _ (WeilConjectures.Etale.termIsTerminal X) e
  have : PreconnectedSpace (unop (op (WeilConjectures.Etale.termObj X))).left := inferInstanceAs (PreconnectedSpace X)
  obtain ⟨a, ha⟩ := ((FiniteFields.Betti.Artin.phiLC A).hom.app (op (WeilConjectures.Etale.termObj X)) s).exists_eq_const
  refine ⟨a, ?_⟩
  have hinj : Function.Injective ((FiniteFields.Betti.Artin.phiLC A).hom.app (op (WeilConjectures.Etale.termObj X))) := by
    have : IsIso ((FiniteFields.Betti.Artin.phiLC (X := X) A).hom.app (op (WeilConjectures.Etale.termObj X))) := by
      infer_instance
    exact (ConcreteCategory.bijective_of_isIso _).1
  have hs : s = WeilConjectures.Etale.cst A (WeilConjectures.Etale.termObj X) a := by
    apply hinj
    rw [ha]
    exact (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.app (op (WeilConjectures.Etale.termObj X)))
      (FiniteFields.Betti.Artin.toSheafify_phiLC (X := X) A)) a).symm
  have hinj' : Function.Injective ((WeilConjectures.Etale.const X A).obj.map (terminal.from (WeilConjectures.Etale.termObj X)).op) := by
    refine Function.LeftInverse.injective (g := (WeilConjectures.Etale.const X A).obj.map
      ((WeilConjectures.Etale.termIsTerminal X).from (⊤_ _)).op) fun x ↦ ?_
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      show (WeilConjectures.Etale.termIsTerminal X).from (⊤_ _) ≫ terminal.from (WeilConjectures.Etale.termObj X) = 𝟙 _ from
        terminalIsTerminal.hom_ext _ _, op_id, CategoryTheory.Functor.map_id]
    rfl
  apply hinj'
  rw [← WeilConjectures.Etale.equiv₀_of (WeilConjectures.Etale.termIsTerminal X), WeilConjectures.Etale.cst_map]
  exact hs

end WeilConjectures.Etale

end

end
