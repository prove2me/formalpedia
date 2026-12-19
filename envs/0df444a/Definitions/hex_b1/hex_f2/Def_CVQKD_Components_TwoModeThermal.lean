-- Prove2me | Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal
-- name    : CVQKD_Components_TwoModeThermal
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:24.589305+00:00
-- url     : https://prove2.me/theorems/b1f2a1c8-23f8-55fa-a4be-d3935b314036
-- title:
--   CVQKD definitions for Components / TwoModeThermal
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.TwoModeThermal` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The literal full two-mode thermal diagonal and its coherent-vector action. All series converge in the existing genuine trace norm, including zero ratios. Specifically, it provides `twoModeThermalCoherentFactor`, `twoModeThermalOperator`, `twoModeThermalScale`, `twoModeThermalTerm`, `twoModeThermalTerm_positive`, `twoModeThermalTerm_trace`, `twoModeThermalWeight`, `twoModeThermalWeight_eq`, `twoModeThermalWeight_nonneg` (9 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.TwoModeThermal` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/TwoModeThermal.lean#L13-L118

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

/-! The literal full two-mode thermal diagonal and its coherent-vector action.
All series converge in the existing genuine trace norm, including zero ratios. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

def twoModeThermalWeight (r₁ r₂ : ℝ) (k : ℕ × ℕ) : ℝ :=
  (1 - r₁) * (1 - r₂) * r₁ ^ k.1 * r₂ ^ k.2

theorem twoModeThermalWeight_eq (r₁ r₂ : ℝ) (k : ℕ × ℕ) :
    twoModeThermalWeight r₁ r₂ k = thermalWeight r₁ k.1 * thermalWeight r₂ k.2 := by
  unfold twoModeThermalWeight thermalWeight
  ring

theorem twoModeThermalWeight_nonneg {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) (k : ℕ × ℕ) :
    0 ≤ twoModeThermalWeight r₁ r₂ k := by
  rw [twoModeThermalWeight_eq]
  exact mul_nonneg (thermalWeight_nonneg h₁₀ h₁₁ _) (thermalWeight_nonneg h₂₀ h₂₁ _)

def twoModeThermalTerm (r₁ r₂ : ℝ) (k : ℕ × ℕ) : HermitianTC (Space (ABModes 1)) :=
  twoModeThermalWeight r₁ r₂ k • rankOneHermitian (twoModeBasis k)

theorem twoModeThermalTerm_positive {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) (k : ℕ × ℕ) :
    Positive (twoModeThermalTerm r₁ r₂ k) :=
  (rankOneHermitian_positive _).smul (twoModeThermalWeight_nonneg h₁₀ h₁₁ h₂₀ h₂₁ k)

theorem twoModeThermalTerm_trace (r₁ r₂ : ℝ) (k : ℕ × ℕ) :
    realTrace (twoModeThermalTerm r₁ r₂ k) = twoModeThermalWeight r₁ r₂ k := by
  simp only [twoModeThermalTerm, map_smul, rankOneHermitian_trace, twoModeBasis_norm,
    one_pow, smul_eq_mul, mul_one]

def twoModeThermalOperator (r₁ r₂ : ℝ) : HermitianTC (Space (ABModes 1)) :=
  densityIntegral (twoModeThermalTerm r₁ r₂) Measure.count

def twoModeThermalScale (r₁ r₂ : ℝ) (u : ℂ × ℂ) : ℂ × ℂ :=
  ((r₁ : ℂ) * u.1, (r₂ : ℂ) * u.2)

def twoModeThermalCoherentFactor (r₁ r₂ : ℝ) (u : ℂ × ℂ) : ℂ :=
  (((1 - r₁) * (1 - r₂) : ℝ) : ℂ) * Complex.exp
    (((‖twoModeAmplitude (twoModeThermalScale r₁ r₂ u)‖ ^ 2 -
      ‖twoModeAmplitude u‖ ^ 2 : ℝ) : ℂ) / 2)

namespace LocalInst_CVQKD_Components_TwoModeThermal
scoped instance : MeasurableSpace (Occupation (ABModes 1)) := ⊤
end LocalInst_CVQKD_Components_TwoModeThermal
open scoped LocalInst_CVQKD_Components_TwoModeThermal

end CVQKD.Components


