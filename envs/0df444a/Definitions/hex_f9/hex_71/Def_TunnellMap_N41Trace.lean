-- Prove2me | Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
-- name    : TunnellMap_N41Trace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T07:30:17.294129+00:00
-- url     : https://prove2.me/theorems/f971ba5a-5409-5422-9d1b-fcc92be014b8
-- title:
--   N41 Trace
-- statement:
--   Definitions and structural lemmas for N41 Trace, from Aakash Gurung (GrgAakash/tunnell-two-to-one-map; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Two-to-one executable map between Tunnell representation sets development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Trace.lean

import Definitions.hex_0e.hex_46.Def_TunnellMap_RecordTrace
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
set_option autoImplicit true
namespace TunnellMap
namespace Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
def framesK41 : FrameFamily 41 := framesExecK squarefree41
def init41 : DARun 41 := DARun.initial (sourceRosterExec 41)
def daEvents41 : List (DAEvent 41) := (runWithTrace framesK41 8 init41).2
end Examples41
end TunnellMap


