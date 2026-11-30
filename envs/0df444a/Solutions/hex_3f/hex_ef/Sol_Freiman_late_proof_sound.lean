-- Prove2me | solution 1 for Freiman.late_proof_sound
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:15:21.003385+00:00
-- url     : https://prove2.me/submissions/edd306d7-af40-4138-8e07-999b8867e57e

import Theorems.hex_f1.hex_53.Thm_Freiman_late_proof_from_witness
import Theorems.hex_5c.hex_c5.Thm_Freiman_cert_witness_excludes
import Definitions.hex_a8.hex_cb.Def_Freiman_lateGeometry
import Mathlib.Tactic

set_option maxRecDepth 8000
set_option maxHeartbeats 0

open Freiman

theorem solution : ∀ C : LateCatalog, lateAllWitnesses C → lateProofSound C := by
  exact late_proof_from_witness cert_witness_excludes
