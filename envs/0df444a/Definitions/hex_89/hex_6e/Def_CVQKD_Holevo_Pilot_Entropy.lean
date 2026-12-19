-- Prove2me | Definitions.hex_89.hex_6e.Def_CVQKD_Holevo_Pilot_Entropy
-- name    : CVQKD_Holevo_Pilot_Entropy
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:10.408572+00:00
-- url     : https://prove2.me/theorems/896e1132-f2fa-55fa-a846-9465db311d2b
-- title:
--   CVQKD Gaussian definitions for Holevo / Pilot / Entropy
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Holevo.Pilot.Entropy` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Entropy monotonicity includes occupation zero. Logarithmic enclosures are proved against Real.log using positive rational powers, with no external oracle. Specifically, it provides `bosonicEntropy_derivative` (1 declaration in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Holevo.Pilot.Entropy` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Holevo/Pilot/Entropy.lean#L15-L21

import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Entropy monotonicity includes occupation zero. Logarithmic enclosures are
proved against Real.log using positive rational powers, with no external oracle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JointHolevoPilot
open CVQKD.Parallel.Probability

theorem bosonicEntropy_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt bosonicEntropyNats (Real.log (x + 1) - Real.log x) x := by
  have hp : x + 1 ≠ 0 := by linarith
  have hi : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have ha : HasDerivAt (fun y : ℝ => y + 1) 1 x := hi.add_const 1
  convert! (ha.mul (ha.log hp)).sub (hi.mul (hi.log hx.ne')) using 1
  simp [hp, hx.ne']

end JointHolevoPilot


