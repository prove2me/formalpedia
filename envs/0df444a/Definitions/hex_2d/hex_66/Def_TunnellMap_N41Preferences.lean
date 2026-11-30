-- Prove2me | Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
-- name    : TunnellMap_N41Preferences
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T07:23:23.293904+00:00
-- url     : https://prove2.me/theorems/2d667fbe-b2f2-592c-b3f9-8f9b170a054b
-- title:
--   N41 Preferences
-- statement:
--   Definitions and structural lemmas for N41 Preferences, from Aakash Gurung (GrgAakash/tunnell-two-to-one-map; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Two-to-one executable map between Tunnell representation sets development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
namespace TunnellMap
namespace Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
theorem pos41 : (0 : ℤ) < 41 := by norm_num
end Examples41
end TunnellMap


