-- Prove2me | Definitions.hex_f6.hex_c0.Def_FbddLow_BinaryField
-- name    : FbddLow_BinaryField
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T01:29:08.83591+00:00
-- url     : https://prove2.me/theorems/f6c0e4cb-75d4-594c-bdaf-d2092f689831
-- title:
--   F₂ field-value Boolean encoding
-- statement:
--   `fieldToBit` maps a field element to `true` exactly when it equals 1, and `rowBits` applies that encoding elementwise to an array row, represented as a list. These definitions specify a representation conversion; no operation-count or complexity claim is made.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_77.hex_01.Def_FbddLow_BinaryStorage
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FbddLow.BinaryStorage

/-- A field bit is represented by whether it equals one. -/
def fieldToBit (a : SparseBDD.F) : Bool := decide (a = 1)











def rowBits (row : Array SparseBDD.F) : List Bool := row.toList.map fieldToBit











end FbddLow.BinaryStorage


