-- Prove2me | Definitions.hex_bf.hex_d8.Def_CVQKD_Energy_RadialBall
-- name    : CVQKD_Energy_RadialBall
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:49.321355+00:00
-- url     : https://prove2.me/theorems/bfd8e7c5-9503-5c69-ad71-43511276e0bb
-- title:
--   CVQKD Gaussian definitions for Energy / RadialBall
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Energy.RadialBall` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Squared-radius substitution for the actual Gaussian optical ball. The closed radial boundary and the inclusive photon cutoff are kept explicit. Specifically, it provides `radialBallIntegral` (1 declaration in total).
--
--   Mathematically, these definitions belong to the energy-test moment and radial-ball tail estimates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Energy.RadialBall` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/RadialBall.lean#L10-L12

import Definitions.hex_2a.hex_d5.Def_CVQKD_Energy_GammaTail

/-! Squared-radius substitution for the actual Gaussian optical ball.
The closed radial boundary and the inclusive photon cutoff are kept explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
namespace CVQKD.Energy

def radialBallIntegral (m k : ℕ) (R : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (2 * m - 1 + k) *
    (if r ^ 2 ≤ R then Real.exp (-r ^ 2) else 0)

end CVQKD.Energy


