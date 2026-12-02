-- Prove2me | Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
-- name    : UnitaryProducts_PaperProof_GapAdapted
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:36:04.688168+00:00
-- url     : https://prove2.me/theorems/9c257d1c-5d86-5067-a63f-8cd77e5a122f
-- title:
--   Gap Adapted
-- statement:
--   Definitions and structural lemmas for Gap Adapted, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
def gapInterp (H₀ H₁ : 𝕄) (x : ℝ) : 𝕄 := (1 - x) • H₀ + x • H₁
theorem gapInterp_hermitian {H₀ H₁ : 𝕄}
    (h₀ : H₀.IsHermitian) (h₁ : H₁.IsHermitian) (x : ℝ) :
    (gapInterp H₀ H₁ x).IsHermitian := by
  exact (IsSelfAdjoint.smul (isSelfAdjoint_iff.mpr (star_trivial _)) h₀).add
    (IsSelfAdjoint.smul (isSelfAdjoint_iff.mpr (star_trivial _)) h₁)
def gapEigen (H₀ H₁ : 𝕄) (h₀ : H₀.IsHermitian) (h₁ : H₁.IsHermitian)
    (k : Fin (d + 1)) (x : ℝ) : ℝ :=
  (gapInterp_hermitian h₀ h₁ x).eigenvalues₀ ⟨k, by simpa using k.isLt⟩
def IsLeastGap (H₀ H₁ : 𝕄) (h₀ : H₀.IsHermitian) (h₁ : H₁.IsHermitian)
    (x Γ : ℝ) : Prop :=
  (∃ k, 0 < gapEigen H₀ H₁ h₀ h₁ k x - gapEigen H₀ H₁ h₀ h₁ (Fin.last d) x ∧
    Γ = gapEigen H₀ H₁ h₀ h₁ k x - gapEigen H₀ H₁ h₀ h₁ (Fin.last d) x) ∧
  ∀ k, gapEigen H₀ H₁ h₀ h₁ (Fin.last d) x < gapEigen H₀ H₁ h₀ h₁ k x →
    Γ ≤ gapEigen H₀ H₁ h₀ h₁ k x - gapEigen H₀ H₁ h₀ h₁ (Fin.last d) x
def gapOrderCoefficient (p K : ℝ) : ℝ :=
  let A := p * K / (p - 1)
  let c₀ := cellConstant 2
  let b := cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2
  4 * c₀ * 2 ^ p * A * 2 ^ (p - 1) + 4 * 4 ^ p * (p / 24 + p * frameMult 2 + b) * A ^ 2
end UnitaryProducts.PaperProof


