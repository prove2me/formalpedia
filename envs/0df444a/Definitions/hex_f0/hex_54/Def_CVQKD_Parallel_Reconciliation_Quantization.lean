-- Prove2me | Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
-- name    : CVQKD_Parallel_Reconciliation_Quantization
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:10.500798+00:00
-- url     : https://prove2.me/theorems/f05489a6-3bec-5a96-ac14-fb7006f8cb93
-- title:
--   CVQKD definitions for Parallel / Reconciliation / Quantization
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.Quantization` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Literal finite-precision scalar quantisers of v0.5, Section 8. Radial clipping precedes the floor; coefficient floors are signed integer floors. The range proofs concern every admissible scalar input, without an acceptance assumption. Bounds with no radial clipping are stated separately. Specifically, it provides `Quantization`, `coefficientIndex`, `coefficientIndex_lower`, `coefficientIndex_mem`, `coefficientIndex_upper`, `deltaAlpha`, `deltaAlpha_pos`, `measurable_coefficientIndex`, `measurable_radialIndex`, `radialIndex`, and 5 further auxiliary declarations (15 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.Quantization` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/Quantization.lean#L13-L147

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! Literal finite-precision scalar quantisers of v0.5, Section 8.
Radial clipping precedes the floor; coefficient floors are signed integer floors.
The range proofs concern every admissible scalar input, without an acceptance
assumption. Bounds with no radial clipping are stated separately. -/
noncomputable section
open MeasureTheory
namespace CVQKD.Parallel.Reconciliation

/-- The manuscript's two positive mesh widths, with `Δα = 1/J`, and a radial
clipping threshold that is an integer multiple of `Δr`. The energy threshold is
kept separate so that the announcement map is defined before any abort test. -/
structure Quantization where
  deltaR : ℝ
  deltaR_pos : 0 < deltaR
  radialLevels : ℕ
  J : ℕ
  J_pos : 0 < J

namespace Quantization

def deltaAlpha (q : Quantization) : ℝ := 1 / (q.J : ℝ)
def radiusMax (q : Quantization) : ℝ := (q.radialLevels : ℝ) * q.deltaR

def radialIndex (q : Quantization) (r : ℝ) : ℤ :=
  ⌊min r q.radiusMax / q.deltaR⌋

def coefficientIndex (q : Quantization) (a : ℝ) : ℤ :=
  ⌊a / q.deltaAlpha⌋

theorem deltaAlpha_pos (q : Quantization) : 0 < q.deltaAlpha := by
  unfold deltaAlpha
  exact one_div_pos.mpr (by exact_mod_cast q.J_pos)

theorem radiusMax_nonneg (q : Quantization) : 0 ≤ q.radiusMax := by
  exact mul_nonneg (Nat.cast_nonneg _) q.deltaR_pos.le

theorem measurable_radialIndex (q : Quantization) : Measurable q.radialIndex := by
  exact Int.measurable_floor.comp ((measurable_id.min measurable_const).div_const _)

theorem measurable_coefficientIndex (q : Quantization) : Measurable q.coefficientIndex := by
  exact Int.measurable_floor.comp (measurable_id.div_const _)

theorem radialIndex_nonneg (q : Quantization) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ q.radialIndex r := by
  exact Int.floor_nonneg.mpr (div_nonneg (le_min hr q.radiusMax_nonneg) q.deltaR_pos.le)

theorem radialIndex_le (q : Quantization) (r : ℝ) :
    q.radialIndex r ≤ (q.radialLevels : ℤ) := by
  unfold radialIndex
  apply Int.floor_le_iff.mpr
  have h : min r q.radiusMax / q.deltaR ≤ (q.radialLevels : ℝ) := by
    rw [div_le_iff₀ q.deltaR_pos]
    exact min_le_right _ _
  push_cast
  linarith

/-- Exact finite radial alphabet, including its top endpoint. -/
theorem radialIndex_mem (q : Quantization) {r : ℝ} (hr : 0 ≤ r) :
    q.radialIndex r ∈ Finset.Icc 0 (q.radialLevels : ℤ) := by
  exact Finset.mem_Icc.mpr ⟨q.radialIndex_nonneg hr, q.radialIndex_le r⟩

theorem coefficientIndex_lower (q : Quantization) {a : ℝ} (ha : -1 ≤ a) :
    -(q.J : ℤ) ≤ q.coefficientIndex a := by
  apply Int.le_floor.mpr
  rw [le_div_iff₀ q.deltaAlpha_pos]
  simpa [deltaAlpha, ne_of_gt (show (0 : ℝ) < q.J by exact_mod_cast q.J_pos)] using ha

theorem coefficientIndex_upper (q : Quantization) {a : ℝ} (ha : a ≤ 1) :
    q.coefficientIndex a ≤ (q.J : ℤ) := by
  apply Int.floor_le_iff.mpr
  have h : a / q.deltaAlpha ≤ (q.J : ℝ) := by
    rw [div_le_iff₀ q.deltaAlpha_pos]
    simpa [deltaAlpha, ne_of_gt (show (0 : ℝ) < q.J by exact_mod_cast q.J_pos)] using ha
  push_cast
  linarith

/-- Both `-J` and `J` are retained: the signed alphabet has `2 J + 1` values. -/
theorem coefficientIndex_mem (q : Quantization) {a : ℝ} (ha : -1 ≤ a ∧ a ≤ 1) :
    q.coefficientIndex a ∈ Finset.Icc (-(q.J : ℤ)) (q.J : ℤ) := by
  exact Finset.mem_Icc.mpr ⟨q.coefficientIndex_lower ha.1, q.coefficientIndex_upper ha.2⟩

end Quantization
end CVQKD.Parallel.Reconciliation


