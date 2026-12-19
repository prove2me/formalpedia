-- Prove2me | Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
-- name    : CVQKD_Resolution_KernelFourier
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:37.47646+00:00
-- url     : https://prove2.me/theorems/86e732a3-cd43-50fc-9c69-f8367eae2024
-- title:
--   CVQKD definitions for Resolution / KernelFourier
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.KernelFourier` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `circleAverage_conj_pow_mul_pow`, `circleAverage_zpow` (2 declarations in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.KernelFourier` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/KernelFourier.lean#L12-L50

import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_18.hex_74.Def_CVQKD_Resolution_SectorSpan
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric Real
namespace CVQKD.Resolution
open CVQKD.Fock

 theorem circleAverage_zpow (r : ℤ) :
    circleAverage (fun z : ℂ => z ^ r) 0 1 = if r = 0 then 1 else 0 := by
  by_cases hr : r = 0
  · subst r
    simp only [zpow_zero, ite_true]
    exact circleAverage_const (1 : ℂ) 0 1
  rw [if_neg hr, circleAverage_eq_circleIntegral (by norm_num : (1 : ℝ) ≠ 0)]
  have he : (∮ z in C((0 : ℂ), 1), (z - 0)⁻¹ • z ^ r) =
      ∮ z in C((0 : ℂ), 1), (z - 0) ^ (r - 1) := by
    apply circleIntegral.integral_congr (by norm_num)
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      simp [h] at hz
    simp only [sub_zero, smul_eq_mul]
    rw [← zpow_neg_one, ← zpow_add₀ hz0]
    congr 1
    omega
  rw [he, circleIntegral.integral_sub_zpow_of_ne (by omega : r - 1 ≠ -1), smul_zero]

theorem circleAverage_conj_pow_mul_pow (l j : ℕ) :
    circleAverage (fun z : ℂ => conj z ^ l * z ^ j) 0 1 = if l = j then 1 else 0 := by
  have he : circleAverage (fun z : ℂ => conj z ^ l * z ^ j) 0 1 =
      circleAverage (fun z : ℂ => z ^ ((j : ℤ) - l)) 0 1 := by
    apply circleAverage_congr_sphere
    intro z hz
    have hzn : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right, abs_one] using hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hzn
    dsimp only
    rw [← Complex.inv_eq_conj hzn, ← zpow_natCast z j, ← zpow_natCast z⁻¹ l,
      inv_zpow, ← zpow_neg, ← zpow_add₀ hz0]
    congr 1
    omega
  rw [he, circleAverage_zpow]
  by_cases h : l = j
  · subst j
    simp
  · have hne : (j : ℤ) - l ≠ 0 := by omega
    simp only [if_neg hne, if_neg h]

end CVQKD.Resolution


