-- Prove2me | Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
-- name    : UnitaryProducts_Evolution_Simulation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:02:26.956476+00:00
-- url     : https://prove2.me/theorems/73711988-e194-5595-8720-7d9953b815e5
-- title:
--   Simulation
-- statement:
--   Definitions and structural lemmas for Simulation, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators
namespace UnitaryProducts.Paper.UnitStepsProse
end UnitaryProducts.Paper.UnitStepsProse
namespace UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormOneClass A]
end UnitaryProducts.Corrector
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
noncomputable def evalCLM (v : EuclideanSpace ℂ (Fin d)) : 𝕄 →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) X v
      map_add' := by intro X Y; simp
      map_smul' := by intro c X; simp }
    ‖v‖ fun X ↦ by
      rw [mul_comm, ← Matrix.l2_opNorm_toEuclideanCLM X]
      exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) X) v
end UnitaryProducts
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def SolvesSchrodinger (H U : ℝ → 𝕄) (a b : ℝ) : Prop :=
  ∀ s ∈ Icc a b, HasDerivWithinAt U (-I • (H s * U s)) (Icc a b) s
noncomputable def evol (G : 𝕄) (u : ℝ) : 𝕄 := exp (u • (-I • G))
def switchTime (τ : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range j, τ i
noncomputable def pieceProduct (τ : ℕ → ℝ) (G : ℕ → 𝕄) : ℕ → 𝕄
  | 0 => 1
  | n + 1 => evol (G n) (τ n) * pieceProduct τ G n
noncomputable def level (k : ℕ) (x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊(2 : ℝ) ^ k * x⌋ else ⌈(2 : ℝ) ^ k * x⌉
noncomputable def truncBits (k : ℕ) (x : ℝ) : ℝ := (level k x : ℝ) / 2 ^ k
noncomputable def truncBitsC (k : ℕ) (z : ℂ) : ℂ := ⟨truncBits k z.re, truncBits k z.im⟩
noncomputable def truncHerm (k : ℕ) (A : 𝕄) : 𝕄 :=
  Matrix.of fun i j ↦ truncBitsC k (A i j)
end UnitaryProducts


