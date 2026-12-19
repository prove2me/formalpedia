-- Prove2me | Definitions.hex_4b.hex_5f.Def_CVQKD_Gaussian_SectorEnvelope
-- name    : CVQKD_Gaussian_SectorEnvelope
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:31.930802+00:00
-- url     : https://prove2.me/theorems/4b5f5889-cc20-5b8f-b0ff-4f9ac5323632
-- title:
--   CVQKD definitions for Gaussian / SectorEnvelope
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Gaussian.SectorEnvelope` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `Bnk`, `sectorWeight` (2 declarations in total).
--
--   Mathematically, these definitions belong to the Gaussian de Finetti scalar tail bounds, regularized beta integrals, and coherent-state mixtures layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Gaussian.SectorEnvelope` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Gaussian/SectorEnvelope.lean#L7-L16

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial

noncomputable section
open scoped BigOperators
namespace CVQKD.Gaussian

/-- The coefficient of a single beta survival term after radial cancellation. -/
def sectorWeight (n j l : ℕ) : ℝ :=
  (((n : ℝ) + j - 1) * ((n : ℝ) + j - 2) *
    ((n : ℝ) + l - 1) * ((n : ℝ) + l - 2)) /
    (((n : ℝ) - 1) * ((n : ℝ) - 3))

/-- Exactly the manuscript's scalar prefactor; no sector-dimension multiplier. -/
def Bnk (n K : ℕ) : ℝ :=
  ((K : ℝ) + 1) * ((n : ℝ) + K - 1) ^ 2 * ((n : ℝ) + K - 2) ^ 2 /
    (((n : ℝ) - 1) * ((n : ℝ) - 3))

end CVQKD.Gaussian


