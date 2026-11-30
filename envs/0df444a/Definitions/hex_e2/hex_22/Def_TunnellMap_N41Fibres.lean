-- Prove2me | Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
-- name    : TunnellMap_N41Fibres
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T07:47:48.326811+00:00
-- url     : https://prove2.me/theorems/e22295c7-c1b5-584c-8408-9479077bdbd2
-- title:
--   N41 Fibres
-- statement:
--   Definitions and structural lemmas for N41 Fibres, from Aakash Gurung (GrgAakash/tunnell-two-to-one-map; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Two-to-one executable map between Tunnell representation sets development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean

import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
set_option autoImplicit true
namespace TunnellMap
namespace Examples41
open RecordDA
set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000
def targetDirect41 : ARep 41 := ⟨⟨2, -1, 1⟩, by norm_num [aForm]⟩
def sourceDirect41a : BRep 41 := ⟨⟨2, -1, 2⟩, by norm_num [bForm]⟩
def sourceDirect41b : BRep 41 := ⟨⟨-4, -1, 1⟩, by norm_num [bForm]⟩
def targetResidual41 : ARep 41 := ⟨⟨4, -3, 0⟩, by norm_num [aForm]⟩
def sourceResidual41a : BRep 41 := ⟨⟨4, -3, 0⟩, by norm_num [bForm]⟩
def sourceResidual41b : BRep 41 := ⟨⟨-2, -5, 1⟩, by norm_num [bForm]⟩
def fibreCheck41 (p : BRep 41) : Bool :=
  (decide (paperTunnellMapExecK pos41 squarefree41 t1 8 p = targetDirect41) ==
      (decide (p = sourceDirect41a) || decide (p = sourceDirect41b))) &&
    (decide (paperTunnellMapExecK pos41 squarefree41 t1 8 p = targetResidual41) ==
      (decide (p = sourceResidual41a) || decide (p = sourceResidual41b)))
end Examples41
end TunnellMap


