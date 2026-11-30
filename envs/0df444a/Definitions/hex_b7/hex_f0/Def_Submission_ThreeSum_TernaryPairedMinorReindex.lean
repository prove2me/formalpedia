-- Prove2me | Definitions.hex_b7.hex_f0.Def_Submission_ThreeSum_TernaryPairedMinorReindex
-- name    : Submission_ThreeSum_TernaryPairedMinorReindex
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-03T07:58:29.891238+00:00
-- url     : https://prove2.me/theorems/b7f0e462-3554-4e85-976f-4b5ed940a510
-- title:
--   Ternary Paired Minor Reindex
-- statement:
--   Definitions and structural lemmas for Ternary Paired Minor Reindex, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryPairedMinorReindex.lean

import Definitions.hex_a0.hex_15.Def_Submission_ThreeSum_TernaryPairedPotential
set_option autoImplicit false
noncomputable section
namespace ThreeSum.TernaryPairedMinorReindex
open Matrix Finset TernaryPairedPotential
open scoped BigOperators
end ThreeSum.TernaryPairedMinorReindex


