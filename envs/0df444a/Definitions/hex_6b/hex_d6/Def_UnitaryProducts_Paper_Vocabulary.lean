-- Prove2me | Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
-- name    : UnitaryProducts_Paper_Vocabulary
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:16:54.918387+00:00
-- url     : https://prove2.me/theorems/6bd670e8-8682-551b-8d0f-b2adce2ccf1a
-- title:
--   Vocabulary
-- statement:
--   Definitions and structural lemmas for Vocabulary, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Set Real Complex Filter
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def IsTimeDepHamiltonian (H : ℝ → 𝕄) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian
def HasLipschitzDerivative (H Hd : ℝ → 𝕄) (L : ℝ) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s) ∧
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Hd t - Hd s‖ ≤ L * |t - s|
def HasSpectralWidth (A : 𝕄) (w : ℝ) : Prop :=
  ∀ x ∈ spectrum ℝ A, ∀ y ∈ spectrum ℝ A, |x - y| ≤ w
def HasSampleWidth (H : ℝ → 𝕄) (T : ℕ) (w : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ T → HasSpectralWidth (H ((j : ℝ) / T)) w
def HasWidth (H : ℝ → 𝕄) (w : ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, HasSpectralWidth (H s) w
def generatedEvolution (G : ℝ → 𝕄) (T : ℝ) : ℝ → 𝕄 :=
  open Classical in
  if h : ∃ U, IsEvolution G U 0 T then h.choose else fun _ ↦ 1
def evolution (H : ℝ → 𝕄) (T : ℝ) : ℝ → 𝕄 :=
  generatedEvolution (fun t ↦ H (t / T)) T
def roundedEvolution (H : ℝ → 𝕄) (T : ℕ) : ℝ → 𝕄 :=
  generatedEvolution (fun t ↦ H (sample T (t / T))) T
def HasInverseCubeGrowth (f : ℝ → ℝ) : Prop :=
  Asymptotics.IsBigO (𝓝[>] 0) (fun δ ↦ f (2 * π - δ)) (fun δ : ℝ ↦ 1 / δ ^ 3)
def HasUnitaryBand (W : ℝ → 𝕄) (α β : ℝ → ℝ) : Prop :=
  (walk W 1).1 ∧
  (∀ s ∈ Icc (0 : ℝ) 1, α s < β s ∧ β s < α s + 2 * π) ∧
  spectralWindowFamily true W α β ∧
  ContinuousOn (fun s ↦ spectralWindowGap true (W s) (α s) (β s)) (Icc 0 1)
def IsBandLogarithm (W : ℝ → 𝕄) (α : ℝ → ℝ) (H : ℝ → 𝕄) : Prop :=
  IsTimeDepHamiltonian H ∧
  (∀ s ∈ Icc (0 : ℝ) 1, UnitaryProducts.evol (H s) 1 = W s) ∧
  (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ spectrum ℝ (H s), x ∈ Ioo (α s) (α s + 2 * π)) ∧
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ (B : 𝕄), B.IsHermitian →
    (∀ x ∈ spectrum ℝ B, x ∈ Ioo (α s) (α s + 2 * π)) →
    UnitaryProducts.evol B 1 = W s → B = H s
end UnitaryProducts.Paper


