-- Prove2me | Definitions.hex_5a.hex_42.Def_WeilConjectures_TraceFormula_PerfectModelHeavy
-- name    : WeilConjectures_TraceFormula_PerfectModelHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:25:31.756684+00:00
-- url     : https://prove2.me/theorems/5a42f96f-5860-5859-ac91-7e0f2d195b8e
-- title:
--   The Lefschetz trace formula from a perfect model
-- statement:
--   A perfect model yields a perfect complex over $\mathbb Z_\ell$ as an ℓ-adic limit (`perfect_padic_limit`), and, under the gluing trace hypothesis, the fixed point counts of powers of geometric Frobenius equal the alternating sums of traces on $H^i(\bar X,\mathbb Q_\ell)$ (`weilTrace_of_glue`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_TraceFormula_PerfectModel`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   SGA 4½, Rapport, Thm. 3.2; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_09.hex_cf.Def_FiniteFields_FiniteField_ExtensionComplement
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
import Definitions.hex_21.hex_90.Def_WeilConjectures_TraceFormula_LevelSystemHeavy
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Definitions.hex_46.hex_d8.Def_WeilConjectures_TraceFormula_PerfectModelComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Lefschetz trace formula from a perfect model -/

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula

open WeilConjectures.Etale

universe u

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem perfect_padic_limit {X : Scheme.{u}} {g : X ⟶ X} {N : ℕ} (M : PerfectModel ℓ X g N) :
    (∀ ν i, (M.S.Cz.d i).map (PadicInt.toZModPow (ν + 1)) = (M.S.C ν).d i) ∧
    (∀ i, Nonempty (Hint ℓ X i ≃ₗ[ℤ_[ℓ]] M.S.Cz.H i)) ∧
    (∀ i, FiniteDimensional ℚ_[ℓ] (Hrat ℓ X i)) ∧
    (∀ i, N < i → Subsingleton (Hrat ℓ X i)) ∧
    ∀ m : ℕ,
      ∑ i ∈ Finset.range (N + 1),
        (-1 : ℚ_[ℓ]) ^ i * LinearMap.trace ℚ_[ℓ] (Hrat ℓ X i) (pullbackRat ℓ g i ^ m) =
          algebraMap ℤ_[ℓ] ℚ_[ℓ] (M.S.altTraceZ N m) ∧
      ∀ ν, PadicInt.toZModPow (ν + 1) (M.S.altTraceZ N m) =
        ∑ i ∈ Finset.range (N + 1), (-1) ^ i * Matrix.trace (M.S.φ ν i ^ m) := by
  refine ⟨M.S.Cz_map, fun i ↦ ⟨M.hintEquiv i⟩, fun i ↦ ?_, fun i hi ↦ ?_, fun m ↦ ⟨?_, ?_⟩⟩
  · exact LinearEquiv.finiteDimensional (M.hratEquiv i).symm
  · have := MatCx.subsingleton_H (C := M.S.Cq) (M.r_eq_zero i hi)
    exact (M.hratEquiv i).toEquiv.subsingleton
  · rw [← M.S.altTrace_rat N M.r_eq_zero m]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [M.trace_pullbackRat_pow]
  · exact M.S.toZModPow_altTraceZ N m

section Weil

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

theorem weilTrace_of_glue {n : ℕ} (M : PerfectModel ℓ (geom f) (geomFrob p f) (2 * n))
    (hT : GlueTraceHyp p f ℓ M) :
    (∀ i, FiniteDimensional ℚ_[ℓ] (Hrat ℓ (geom f) i)) ∧
    (∀ m, 1 ≤ m → (pointCount p f m : ℚ_[ℓ]) =
      ∑ i ∈ Finset.range (2 * n + 1),
        (-1) ^ i * LinearMap.trace ℚ_[ℓ] (Hrat ℓ (geom f) i) (Frob p f ℓ i ^ m)) := by
  obtain ⟨-, -, hfin, -, htr⟩ := perfect_padic_limit M
  refine ⟨hfin, fun m hm ↦ ?_⟩
  obtain ⟨h1, h2⟩ := htr m
  have ht : M.S.altTraceZ (2 * n) m = (pointCount p f m : ℤ_[ℓ]) := padic_ext fun ν ↦ by
    rw [h2, ← hT m hm ν, map_natCast]
  change _ = ∑ i ∈ Finset.range (2 * n + 1),
    (-1 : ℚ_[ℓ]) ^ i * LinearMap.trace ℚ_[ℓ] (Hrat ℓ (geom f) i) (pullbackRat ℓ (geomFrob p f) i ^ m)
  rw [h1, ht, map_natCast]

end Weil

end WeilConjectures.TraceFormula


