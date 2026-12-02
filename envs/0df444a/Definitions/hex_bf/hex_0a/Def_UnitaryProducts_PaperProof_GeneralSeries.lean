-- Prove2me | Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
-- name    : UnitaryProducts_PaperProof_GeneralSeries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:19:18.797191+00:00
-- url     : https://prove2.me/theorems/bf0a5208-e093-5f07-9eed-1b19be88c6aa
-- title:
--   General Series
-- statement:
--   Definitions and structural lemmas for General Series, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
namespace UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
structure NonnegativeSeries (c : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ c n
  converges : ∀ r : ℝ, 0 ≤ r → r < 2 * π → Summable (fun n ↦ c n * r ^ n)
def scalarSeries (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n, c n * x ^ n
def algebraSeries {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (c : ℕ → ℝ) (a : A) : A := ∑' n, (c n : ℂ) • a ^ n
section BanachAlgebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
end BanachAlgebra
section BanachSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]
end BanachSpace
def commutatorSeries (c : ℕ → ℝ) (Ω D : 𝕄) : 𝕄 := algebraSeries c (adL Ω) D
def withoutConstant (c : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else c n
theorem NonnegativeSeries.withoutConstant {c : ℕ → ℝ} (hc : NonnegativeSeries c) :
    NonnegativeSeries (withoutConstant c) where
  nonneg := fun n ↦ by
    simp only [UnitaryProducts.PaperProof.withoutConstant]
    split_ifs
    · exact le_rfl
    · exact hc.nonneg n
  converges := by
    intro r hr0 hr
    apply Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (hc.converges r hr0 hr)
    · have hn : 0 ≤ UnitaryProducts.PaperProof.withoutConstant c n := by
        simp only [UnitaryProducts.PaperProof.withoutConstant]
        split_ifs
        · exact le_rfl
        · exact hc.nonneg n
      exact mul_nonneg hn (pow_nonneg hr0 n)
    · dsimp only [UnitaryProducts.PaperProof.withoutConstant]
      split_ifs
      · exact (by simpa using mul_nonneg (hc.nonneg n) (pow_nonneg hr0 n))
      · exact le_rfl
end UnitaryProducts.PaperProof


