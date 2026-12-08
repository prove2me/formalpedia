-- Prove2me | solution 2 for OptimalAffinity.stationaryY_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:08.381488+00:00
-- url     : https://prove2.me/submissions/3a606e80-95e0-4c80-927b-7766563b33ca

module
public import Definitions.hex_1a.hex_5e.Def_proofs_OptimalAffinity_Affinity
public import Definitions.hex_72.hex_d3.Def_proofs_OptimalAffinity_SourceBridge
set_option autoImplicit true
@[expose] public section
public section
open OptimalAffinity
noncomputable section
theorem solution : Continuous stationaryY := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold stationaryY; first | fun_prop | continuity | measurability | simp_all | aesop)
