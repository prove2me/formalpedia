-- Prove2me | Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
-- name    : TunnellMap_N41Matching
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T07:39:14.06224+00:00
-- url     : https://prove2.me/theorems/7a492c1c-23a0-58a2-92f9-928745345d16
-- title:
--   N41 Matching
-- statement:
--   Definitions and structural lemmas for N41 Matching, from Aakash Gurung (GrgAakash/tunnell-two-to-one-map; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Two-to-one executable map between Tunnell representation sets development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
set_option autoImplicit true
namespace TunnellMap
namespace Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
def proposalCount41 (s : BResidual 41) : ℕ :=
  daEvents41.countP fun e => decide (e.proposer = s)
def proposalSteps41 : ℕ := daEvents41.length
def generatorAdvances41 : ℕ := daEvents41.length
def heldKeyComparisons41 : ℕ :=
  daEvents41.countP fun e => decide (e.outcome ≠ DAOutcome.accept)
end Examples41
end TunnellMap


