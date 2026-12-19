-- Prove2me | Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
-- name    : CVQKD_Parallel_Reconciliation_Protocol_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:23:19.641337+00:00
-- url     : https://prove2.me/theorems/12893b3f-8602-573e-9200-d3c87d6aba98
-- title:
--   CVQKD Gaussian definitions for Parallel / Reconciliation / Protocol (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.Protocol` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Parallel_Reconciliation_Protocol` with the additional declarations required specifically by the Gaussian-modulation proof. The fixed-code, fixed-length pre-hashing protocol. The decoder cannot receive the verification seed: its guess is fixed from X,C0,HZ first. All public data-dependent messages are C0, the m-bit syndrome and the r-bit tag. The ready and accepted flags are fixed on the accepted branch. Specifically, it provides `VerificationTag` (1 declaration in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.Protocol` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/Protocol.lean#L16-L16

import Definitions.hex_ef.hex_9a.Def_CVQKD_Parallel_Reconciliation_AcceptanceBox
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_02.hex_db.Def_CVQKD_Parallel_Reconciliation_Reconstruction

/-! The fixed-code, fixed-length pre-hashing protocol. The decoder cannot
receive the verification seed: its guess is fixed from X,C0,HZ first. All
public data-dependent messages are C0, the m-bit syndrome and the r-bit tag.
The ready and accepted flags are fixed on the accepted branch. -/
noncomputable section
open scoped BigOperators Classical Matrix
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

abbrev VerificationTag (r : ℕ) := Fin r → Bool

end CVQKD.Parallel.Reconciliation


