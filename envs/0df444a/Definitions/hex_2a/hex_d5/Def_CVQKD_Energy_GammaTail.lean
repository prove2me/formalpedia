-- Prove2me | Definitions.hex_2a.hex_d5.Def_CVQKD_Energy_GammaTail
-- name    : CVQKD_Energy_GammaTail
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:20.242701+00:00
-- url     : https://prove2.me/theorems/2ad5bb0e-667a-5b68-b952-068ffdd76a80
-- title:
--   CVQKD Gaussian definitions for Energy / GammaTail
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Energy.GammaTail` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The exact integer-shape Gamma tail, using the pinned Gamma probability measure and its CDF. Only the scalar integral and recurrence needed by the actual optical ball calculation are developed here. Specifically, it provides `gammaPDFReal_nat_succ`, `photonBallTail_eq_integral`, `photonBallTail_eq_intervalIntegral`, `photonBallTail_nonneg`, `photonBallTail_zero` (5 declarations in total).
--
--   Mathematically, these definitions belong to the energy-test moment and radial-ball tail estimates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Energy.GammaTail` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/GammaTail.lean#L14-L119

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The exact integer-shape Gamma tail, using the pinned Gamma probability
measure and its CDF. Only the scalar integral and recurrence needed by the
actual optical ball calculation are developed here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MeasureTheory Set ProbabilityTheory
namespace CVQKD.Energy

theorem gammaPDFReal_nat_succ (k : ℕ) (t : ℝ) :
    gammaPDFReal ((k : ℝ) + 1) 1 t =
      (Ici (0 : ℝ)).indicator
        (fun x => (k.factorial : ℝ)⁻¹ * (Real.exp (-x) * x ^ k)) t := by
  by_cases ht : 0 ≤ t
  · simp only [gammaPDFReal, Set.indicator, Set.mem_Ici, if_pos ht,
      Real.one_rpow, Real.Gamma_nat_eq_factorial, add_sub_cancel_right,
      Real.rpow_natCast, one_mul, one_div]
    ring
  · simp only [gammaPDFReal, Set.indicator, Set.mem_Ici, if_neg ht]

theorem photonBallTail_nonneg (m L : ℕ) (R : ℝ) : 0 ≤ photonBallTail m L R :=
  cdf_nonneg _ _

/-- Exact scalar integral, including the lower and upper endpoints. -/
theorem photonBallTail_eq_integral {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (R : ℝ) :
    photonBallTail m L R = ((m + L - 1).factorial : ℝ)⁻¹ *
      ∫ t in Icc 0 R, Real.exp (-t) * t ^ (m + L - 1) := by
  have hs : (0 : ℝ) < (m : ℝ) + (L : ℝ) := by exact_mod_cast (show 0 < m + L by omega)
  rw [photonBallTail, cdf_gammaMeasure_eq_integral hs (by norm_num)]
  have he : (m : ℝ) + (L : ℝ) = ((m + L - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ m + L by omega)).symm
  rw [he]
  simp_rw [gammaPDFReal_nat_succ]
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Ici_inter_Iic, integral_const_mul]

theorem photonBallTail_eq_intervalIntegral {m : ℕ} (hm : 1 ≤ m)
    (L : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    photonBallTail m L R = ((m + L - 1).factorial : ℝ)⁻¹ *
      ∫ t in (0 : ℝ)..R, Real.exp (-t) * t ^ (m + L - 1) := by
  rw [photonBallTail_eq_integral hm, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hR]

@[simp] theorem photonBallTail_zero {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    photonBallTail m L 0 = 0 := by
  rw [photonBallTail_eq_intervalIntegral hm L le_rfl]
  simp

end CVQKD.Energy


