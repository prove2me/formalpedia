-- Prove2me | Definitions.hex_8f.hex_14.Def_WeilConjectures_TraceFormula_HomotopyLevelSystemComplement
-- name    : WeilConjectures_TraceFormula_HomotopyLevelSystemComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:25:19.97552+00:00
-- url     : https://prove2.me/theorems/8f1432cf-3e7a-5342-8cd7-429ef68f0eb8
-- title:
--   Homotopies and traces in matrix complexes
-- statement:
--   For endomorphisms of a matrix complex and a homotopy $s$: products with homotopic endomorphisms are homotopic (`mul_htpy`, `htpy_mul`), powers of homotopic endomorphisms differ by a homotopy (`pow_eq_add_htpy`), and traces of products with a homotopy into a zero term vanish (`trace_mul_eq_zero_of_rank`).
--
--   **Formalization Note.** A complement to the published file `WeilConjectures_TraceFormula_HomotopyLevelSystem`, holding declarations of the same source module that the published file lacks.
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
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Definitions.hex_46.hex_d8.Def_WeilConjectures_TraceFormula_PerfectModelComplement
import Definitions.hex_34.hex_88.Def_WeilConjectures_WeilAssembly
import Definitions.hex_3f.hex_e5.Def_WeilConjectures_WeilCohomology_Duality
import Definitions.hex_06.hex_5a.Def_WeilConjectures_Zeta
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Definitions.hex_74.hex_8f.Def_WeilConjectures_TraceFormula_HomotopyLevelSystem

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Homotopies and traces in matrix complexes -/

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Assembly

open WeilConjectures.Etale WeilConjectures.TraceFormula

universe u

section Htpy

variable {R : Type*} [CommRing R] {r : ℕ → ℕ}

variable {C : MatCx R r}

lemma mul_htpy {ψ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hψ : C.IsEndo ψ)
    (s : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) (i : ℕ) :
    ψ i * htpy C s i = htpy C (fun j ↦ ψ j * s j) i := by
  cases i with
  | zero => simp only [htpy, Matrix.mul_assoc]
  | succ i =>
    simp only [htpy, Matrix.mul_add]
    rw [← Matrix.mul_assoc (ψ (i + 1)) (C.d i), hψ i, Matrix.mul_assoc, Matrix.mul_assoc]

lemma htpy_mul {ψ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hψ : C.IsEndo ψ)
    (s : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) (i : ℕ) :
    htpy C s i * ψ i = htpy C (fun j ↦ s j * ψ (j + 1)) i := by
  cases i with
  | zero => simp only [htpy, Matrix.mul_assoc, hψ 0]
  | succ i =>
    simp only [htpy, Matrix.add_mul, Matrix.mul_assoc, hψ (i + 1)]

lemma pow_eq_add_htpy {φ ψ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ)
    (hψ : C.IsEndo ψ) (s : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R)
    (h : ∀ i, ψ i = φ i + htpy C s i) (m : ℕ) :
    ∃ t : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R, ∀ i, ψ i ^ m = φ i ^ m + htpy C t i := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 0, fun i ↦ ?_⟩
    rw [htpy_zero', pow_zero, pow_zero, add_zero]
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨fun j ↦ φ j ^ m * s j + t j * ψ (j + 1), fun i ↦ ?_⟩
    rw [htpy_add, ← mul_htpy (hφ.pow m), ← htpy_mul hψ, pow_succ, pow_succ, ht i, Matrix.add_mul,
      h i, Matrix.mul_add]
    abel

lemma trace_mul_eq_zero_of_rank {i : ℕ} (hr : r (i + 1) = 0) (s : Matrix (Fin (r i)) (Fin (r (i + 1))) R) :
    Matrix.trace (s * C.d i) = 0 := by
  have : IsEmpty (Fin (r (i + 1))) := by rw [hr]; infer_instance
  simp [Matrix.trace, Matrix.mul_apply]

lemma altTrace_htpy_telescope (s : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * Matrix.trace (htpy C s i) =
      (-1) ^ n * Matrix.trace (s n * C.d n) := by
  induction n with
  | zero => simp [htpy]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    change _ + _ * Matrix.trace (C.d n * s n + s (n + 1) * C.d (n + 1)) = _
    rw [Matrix.trace_add, Matrix.trace_mul_comm (C.d n) (s n), pow_succ]
    ring

lemma altTrace_htpy (s : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) (N : ℕ)
    (hN : ∀ i, N < i → r i = 0) :
    ∑ i ∈ Finset.range (N + 1), (-1 : R) ^ i * Matrix.trace (htpy C s i) = 0 := by
  rw [altTrace_htpy_telescope, trace_mul_eq_zero_of_rank (hN (N + 1) (Nat.lt_succ_self N)),
    mul_zero]

theorem altTrace_pow_eq_of_htpy {φ ψ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ)
    (hψ : C.IsEndo ψ) (s : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R)
    (h : ∀ i, ψ i = φ i + htpy C s i) (N : ℕ) (hN : ∀ i, N < i → r i = 0) (m : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (-1 : R) ^ i * Matrix.trace (ψ i ^ m) =
      ∑ i ∈ Finset.range (N + 1), (-1 : R) ^ i * Matrix.trace (φ i ^ m) := by
  obtain ⟨t, ht⟩ := pow_eq_add_htpy hφ hψ s h m
  simp only [ht, Matrix.trace_add, mul_add, Finset.sum_add_distrib, altTrace_htpy t N hN, add_zero]

end Htpy

variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ → ℕ}

namespace HtpySystem

variable (S : HtpySystem ℓ r)

lemma altTrace_strictify (N : ℕ) (hN : ∀ i, N < i → r i = 0) (ν m : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (-1 : ZMod (ℓ ^ (ν + 1))) ^ i * Matrix.trace (S.strictify.φ ν i ^ m) =
      ∑ i ∈ Finset.range (N + 1), (-1) ^ i * Matrix.trace (S.φ ν i ^ m) :=
  altTrace_pow_eq_of_htpy (S.φ_endo ν) (S.step_endo ν) (S.step ν).k (S.step ν).hψ N hN m

end HtpySystem

section Weil

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

def GlueTraceHtpy {n : ℕ} (M : HtpyModel ℓ (geom f) (geomFrob p f) (2 * n)) : Prop :=
  ∀ m, 1 ≤ m → ∀ ν, ((pointCount p f m : ℕ) : ZMod (ℓ ^ (ν + 1))) =
    ∑ i ∈ Finset.range (2 * n + 1), (-1) ^ i * Matrix.trace (M.S.φ ν i ^ m)

theorem glueTraceHyp_toPerfectModel {n : ℕ} (M : HtpyModel ℓ (geom f) (geomFrob p f) (2 * n))
    (hT : GlueTraceHtpy p f ℓ M) : GlueTraceHyp p f ℓ M.toPerfectModel := by
  intro m hm ν
  rw [hT m hm ν]
  exact (M.S.altTrace_strictify (2 * n) M.r_eq_zero ν m).symm

theorem perfectModelHyp_iff_htpyModelHyp : PerfectModelHyp p ℓ ↔ HtpyModelHyp p ℓ := by
  constructor
  · intro h k _ _ _ n X f hs hg hproj hℓ
    obtain ⟨M⟩ := h k n X f hs hg hproj hℓ
    exact ⟨htpyModelOfPerfect M⟩
  · intro h k _ _ _ n X f hs hg hproj hℓ
    obtain ⟨M⟩ := h k n X f hs hg hproj hℓ
    exact ⟨M.toPerfectModel⟩

end Weil

end WeilConjectures.TraceFormula.Assembly


