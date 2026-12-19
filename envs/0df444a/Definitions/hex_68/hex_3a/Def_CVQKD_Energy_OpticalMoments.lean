-- Prove2me | Definitions.hex_68.hex_3a.Def_CVQKD_Energy_OpticalMoments
-- name    : CVQKD_Energy_OpticalMoments
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:48.981464+00:00
-- url     : https://prove2.me/theorems/683aafc5-3fff-5227-9d60-3ba2298a6ce5
-- title:
--   CVQKD Gaussian definitions for Energy / OpticalMoments
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Energy.OpticalMoments` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Exact ball moments of the already constructed ordinary optical occupation coefficients. Polar disintegration reduces the radial integral to Gamma; the existing full optical moments fix every angular factor, including zero off-diagonal factors. Specifically, it provides `amplitude_real_finrank`, `angularCoeffMoment`, `exponentialCoeff_pair_homogeneous`, `radialGaussianMoment` (4 declarations in total).
--
--   Mathematically, these definitions belong to the energy-test moment and radial-ball tail estimates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Energy.OpticalMoments` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/OpticalMoments.lean#L17-L61

import Definitions.hex_2a.hex_d5.Def_CVQKD_Energy_GammaTail
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_1d.hex_6c.Def_CVQKD_Heterodyne_CoefficientMoments
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Theorems.hex_5f.hex_3e.Thm_CVQKD_Energy_exponentialCoeff_real_smul

/-! Exact ball moments of the already constructed ordinary optical occupation
coefficients. Polar disintegration reduces the radial integral to Gamma;
the existing full optical moments fix every angular factor, including zero
off-diagonal factors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory Set Metric
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne
variable {M : Type*} [Fintype M] [DecidableEq M]

omit [DecidableEq M] in
theorem amplitude_real_finrank : Module.finrank ℝ (Amplitudes M) = 2 * Fintype.card M := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (Amplitudes M)]
  simp

def angularCoeffMoment (d e : Occupation M) : ℂ :=
  ∫ u : sphere (0 : Amplitudes M) 1,
    conj (exponentialCoeff u.val d) * exponentialCoeff u.val e
      ∂(volume : Measure (Amplitudes M)).toSphere

omit [DecidableEq M] in
theorem exponentialCoeff_pair_homogeneous (r : ℝ) (α : Amplitudes M) (d e : Occupation M) :
    conj (exponentialCoeff (r • α) d) * exponentialCoeff (r • α) e =
      (r ^ (d.degree + e.degree) : ℝ) •
        (conj (exponentialCoeff α d) * exponentialCoeff α e) := by
  rw [exponentialCoeff_real_smul, exponentialCoeff_real_smul]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, pow_add, Complex.ofReal_mul]
  ring

def radialGaussianMoment (m k : ℕ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (2 * m - 1 + k) * Real.exp (-r ^ 2)

end CVQKD.Energy


