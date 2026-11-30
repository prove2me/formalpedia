-- Prove2me | Definitions.hex_72.hex_a4.Def_QECert_FifteenWeights_CountChunk9
-- name    : QECert_FifteenWeights_CountChunk9
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-19T01:00:19.340473+00:00
-- url     : https://prove2.me/theorems/72a4c80e-d2ad-4470-8d5a-6c9a20151142
-- title:
--   Code
-- statement:
--   Definitions and structural lemmas for Code, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/FifteenQubitH/Code.lean

import Definitions.hex_36.hex_66.Def_QECert_FifteenWeights_CoreWeights
set_option autoImplicit false
set_option maxHeartbeats 200000
open QEC QEC.Coding QEC.Distillation.BK15
open scoped BigOperators
namespace QEC.Distillation.BK15.CertifiedWeights
theorem block_count_9_0 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 0)).card = 0 := by
  decide +kernel

theorem block_count_9_1 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 1)).card = 0 := by
  decide +kernel

theorem block_count_9_2 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 2)).card = 0 := by
  decide +kernel

theorem block_count_9_3 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 3)).card = 0 := by
  decide +kernel

theorem block_count_9_4 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 4)).card = 6 := by
  decide +kernel

theorem block_count_9_5 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 5)).card = 0 := by
  decide +kernel

theorem block_count_9_6 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 6)).card = 20 := by
  decide +kernel

theorem block_count_9_7 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 7)).card = 0 := by
  decide +kernel

theorem block_count_9_8 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 8)).card = 24 := by
  decide +kernel

theorem block_count_9_9 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 9)).card = 0 := by
  decide +kernel

theorem block_count_9_10 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 10)).card = 12 := by
  decide +kernel

theorem block_count_9_11 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 11)).card = 0 := by
  decide +kernel

theorem block_count_9_12 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 12)).card = 2 := by
  decide +kernel

theorem block_count_9_13 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 13)).card = 0 := by
  decide +kernel

theorem block_count_9_14 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 14)).card = 0 := by
  decide +kernel

theorem block_count_9_15 : ((Finset.univ : Finset (Fin 64)).filter (fun j => certificateWeightBlock 9 j = 15)).card = 0 := by
  decide +kernel

end QEC.Distillation.BK15.CertifiedWeights


