-- Prove2me | Definitions.hex_46.hex_d8.Def_WeilConjectures_TraceFormula_PerfectModelComplement
-- name    : WeilConjectures_TraceFormula_PerfectModelComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:15:14.349026+00:00
-- url     : https://prove2.me/theorems/46d82d6c-cb4c-5517-968f-881fa2a6f06e
-- title:
--   Integral and rational cohomology of a perfect model and Frobenius
-- statement:
--   For a perfect model of the ℓ-adic cohomology of $X$ with an endomorphism $g$: the integral identification is compatible with levels (`toLim_hintEquiv`) and with pullback by $g$ (`hintEquiv_pullbackInt`), and so is the rational one (`hratEquiv_pullbackRat`); conjugation commutes with powers (`linearConj_pow`).
--
--   **Formalization Note.** A complement to the published file `WeilConjectures_TraceFormula_PerfectModel`, holding declarations of the same source module that the published file lacks.
-- source:
--   Auxiliary material of this formalization (ℓ-adic trace formula), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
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
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_4f.hex_d3.Def_FiniteFields_Dwork_Foundations
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_38.hex_15.Def_FiniteFields_FiniteField_Frobenius
import Definitions.hex_73.hex_c3.Def_FiniteFields_LinearAlgebra_Fredholm
import Definitions.hex_9c.hex_99.Def_FiniteFields_LinearAlgebra_TracePower
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius
import Definitions.hex_8a.hex_50.Def_FiniteFields_Schemes_GeneralFrobeniusNaturality
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_4e.hex_65.Def_WeilConjectures_Etale_PadicSystemsComplement
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_cd.hex_41.Def_WeilConjectures_Etale_WeilData
import Definitions.hex_b8.hex_e4.Def_WeilConjectures_InverseRoots
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f3.hex_a5.Def_WeilConjectures_TraceFormula_LevelSystemComplement
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_5e.hex_c2.Def_WeilConjectures_TraceFormula_MatrixComplexComplement
import Definitions.hex_34.hex_88.Def_WeilConjectures_WeilAssembly
import Definitions.hex_3f.hex_e5.Def_WeilConjectures_WeilCohomology_Duality
import Definitions.hex_06.hex_5a.Def_WeilConjectures_Zeta
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Integral and rational cohomology of a perfect model and Frobenius -/

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula

open WeilConjectures.Etale

universe u

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace PerfectModel

variable {X : Scheme.{u}} {g : X ⟶ X} {N : ℕ} (M : PerfectModel ℓ X g N)

lemma toLim_hintEquiv (i ν : ℕ) (x : Hint ℓ X i) :
    M.S.toLevel ν i (M.hintEquiv i x) = M.e ν i (x.1 ν) := by
  rw [← LevelSystem.toLim_apply]
  change (M.S.toLim i (M.hintAddEquiv i x)).1 ν = _
  rw [toLim_hintAddEquiv, hintLimEquiv_apply]

lemma hintEquiv_pullbackInt (i : ℕ) (x : Hint ℓ X i) :
    M.hintEquiv i (pullbackInt ℓ g i x) = MatCx.Hendo M.S.Φ_endo i (M.hintEquiv i x) := by
  apply M.S.toLim_injective i
  refine Subtype.ext (funext fun ν ↦ ?_)
  rw [LevelSystem.toLim_apply, LevelSystem.toLim_apply, toLim_hintEquiv]
  change M.e ν i (pullbackFin ℓ g ν i (x.1 ν)) = _
  rw [M.e_frob, LevelSystem.toLevel,
    MatCx.Hmap_Hendo (M.S.Cz_map ν) M.S.Φ_endo (M.S.φ_endo ν) (M.S.Φ_map ν) i,
    ← LevelSystem.toLevel, toLim_hintEquiv]

lemma hratEquiv_pullbackRat (i : ℕ) :
    (M.hratEquiv i).toLinearMap ∘ₗ pullbackRat ℓ g i =
      MatCx.Hendo M.S.Φq_endo i ∘ₗ (M.hratEquiv i).toLinearMap := by
  have h := M.S.ratEquiv_Hendo i
  refine TensorProduct.AlgebraTensorModule.ext fun q x ↦ ?_
  have hx := LinearMap.congr_fun h (q ⊗ₜ M.hintEquiv i x)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.baseChange_tmul] at hx
  simp only [hratEquiv, pullbackRat, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.baseChange_tmul, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    hintEquiv_pullbackInt]
  exact hx

lemma linearConj_pow {A B : Type*} [AddCommGroup A] [Module ℚ_[ℓ] A] [AddCommGroup B] [Module ℚ_[ℓ] B]
    (e : A ≃ₗ[ℚ_[ℓ]] B) {f : Module.End ℚ_[ℓ] A} {f' : Module.End ℚ_[ℓ] B}
    (h : e.toLinearMap ∘ₗ f = f' ∘ₗ e.toLinearMap) (m : ℕ) :
    e.toLinearMap ∘ₗ (f ^ m) = (f' ^ m) ∘ₗ e.toLinearMap := by
  induction m with
  | zero => ext; simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      ih, LinearMap.comp_assoc, h, LinearMap.comp_assoc]

lemma trace_pullbackRat_pow (i m : ℕ) :
    LinearMap.trace ℚ_[ℓ] (Hrat ℓ X i) (pullbackRat ℓ g i ^ m) =
      LinearMap.trace ℚ_[ℓ] (M.S.Cq.H i) (MatCx.Hendo M.S.Φq_endo i ^ m) :=
  MatCx.trace_eq_of_conj (M.hratEquiv i) (linearConj_pow (M.hratEquiv i) (M.hratEquiv_pullbackRat i) m)

end PerfectModel

section Weil

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

end Weil

end WeilConjectures.TraceFormula


