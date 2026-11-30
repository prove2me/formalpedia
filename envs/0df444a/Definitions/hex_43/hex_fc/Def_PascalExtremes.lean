-- Prove2me | Definitions.hex_43.hex_fc.Def_PascalExtremes
-- name    : PascalExtremes
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T02:10:38.419552+00:00
-- url     : https://prove2.me/theorems/43fca479-76a9-47f2-a9a5-35dbaef44ca4
-- title:
--   Pascal Extremes
-- statement:
--   Definitions and structural lemmas for Pascal Extremes, from Upstream contributors (jfairfaxball-348/Pascal-Extremes; adapted in part under Apache-2.0 from jfairfaxball-348/pascal-minus-one; see pinned LICENSE and README.md)'s pinned Pascal Extremes: sharp prime-power divisibility and least extremal rows for restricted binomial gcds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Pascal-Extremes/blob/a7e414a9e5bcf931c79b2bd4d4ffa81eeb6cfc22/PascalExtremes.lean

module
public import Definitions.hex_f8.hex_c3.Def_PascalExtremes_Basic
public import Definitions.hex_a8.hex_5a.Def_PascalExtremes_Digits
public import Definitions.hex_4c.hex_5e.Def_PascalExtremes_Kummer
public import Definitions.hex_bd.hex_40.Def_PascalExtremes_Powers
public import Definitions.hex_cb.hex_9b.Def_PascalExtremes_CarryBounds
public import Definitions.hex_1a.hex_ff.Def_PascalExtremes_TargetA
public import Definitions.hex_7a.hex_fc.Def_PascalExtremes_Scaling
public import Definitions.hex_15.hex_42.Def_PascalExtremes_TargetAAttainment
public import Definitions.hex_ba.hex_04.Def_PascalExtremes_TargetB
public import Definitions.hex_ce.hex_bb.Def_PascalExtremes_TargetBMinimality
public import Definitions.hex_1a.hex_da.Def_PascalExtremes_Examples
set_option autoImplicit true
@[expose] public section


