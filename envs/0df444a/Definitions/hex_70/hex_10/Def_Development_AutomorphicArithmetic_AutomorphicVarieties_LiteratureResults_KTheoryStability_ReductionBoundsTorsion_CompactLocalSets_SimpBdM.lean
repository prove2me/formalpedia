-- Prove2me | Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:12:18.786274+00:00
-- url     : https://prove2.me/theorems/7010f328-7da3-4009-8d90-18f179598313
-- title:
--   Simp Bd M
-- statement:
--   Definitions and structural lemmas for Simp Bd M, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def Sx (q : ℕ) : Set (Fin q → ℝ) := {t | (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1}
def bary {q : ℕ} (t : Fin q → ℝ) : Fin (q + 1) → ℝ := Fin.cons (1 - ∑ j, t j) t
def KS {q : ℕ} (A : Fin (q + 1) → V →L[ℝ] V) (B : Set V) : Set V :=
  {p | ∃ τ : Fin (q + 1) → ℝ, (∀ j, 0 ≤ τ j) ∧ ∑ j, τ j = 1 ∧
    ∃ y : Fin (q + 1) → V, (∀ j, y j ∈ B) ∧ p = ∑ j, τ j • A j (y j)}
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
def nm (μ : Measure V) (B : Set V) : Measure V := (μ B)⁻¹ • μ.restrict B
def iS {q : ℕ} (ω : V → V [⋀^Fin q]→L[ℝ] ℝ) (y : Fin (q + 1) → V) : ℝ :=
  ∫ t in Sx q, ω (y 0 + ∑ j, t j • (y j.succ - y 0)) fun j => y j.succ - y 0
end PositivityTheory.KB.LocalOverlapAverage.SimpM


