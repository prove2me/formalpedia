-- Prove2me | Definitions.hex_01.hex_97.Def_CVQKD_V035_Protocol
-- name    : CVQKD_V035_Protocol
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:58.69232+00:00
-- url     : https://prove2.me/theorems/0197290f-3bc4-516d-ae25-27839bc93900
-- title:
--   CVQKD Gaussian definitions for V035 / Protocol
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.V035.Protocol` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Exact protocol transfer from weighted scores to the v0.35 convention. All real quotients are exact. The decoder, finite messages, randomness, and energy tests are preserved. Equality of the kernel protocol below identifies the complete batched outputs, not just their acceptance probabilities. Specifically, it provides `Protocol` (1 declaration in total).
--
--   Mathematically, these definitions belong to the integrated finite-key Gaussian-modulated CVQKD security theorems (v0.35/v0.36 namespace) layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.V035.Protocol` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/V035/Protocol.lean#L69-L73

import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_1f.hex_8b.Def_CVQKD_HolevoScore_Kernel_Adapter
import Definitions.hex_6b.hex_e6.Def_CVQKD_HolevoScore_Normalized
import Definitions.hex_3a.hex_b7.Def_CVQKD_HolevoScore_Protocol
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization

/-! Exact protocol transfer from weighted scores to the v0.35 convention.
All real quotients are exact. The decoder, finite messages, randomness, and
energy tests are preserved. Equality of the kernel protocol below identifies
the complete batched outputs, not just their acceptance probabilities. -/
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace CVQKD.V035
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation

/-- A protocol whose test matrix has Bob diagonal exactly one. The Holevo
multiplier belongs to the analytic witness, not to this test matrix. -/
structure Protocol (n m r : ℕ) (q : Quantization) (V : Type*) [Fintype V] where
  data : HolevoScore.Protocol n m r q V
  bob_eq_one : data.score.mB = 1

end CVQKD.V035


