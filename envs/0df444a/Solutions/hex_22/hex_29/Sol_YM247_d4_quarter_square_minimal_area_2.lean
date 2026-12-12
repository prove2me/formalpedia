-- Prove2me | solution 2 for YM247.d4_quarter_square_minimal_area
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:24:10.174695+00:00
-- url     : https://prove2.me/submissions/5ddf4f20-6a45-4ea0-8b26-e27acb7be4a8

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1
import Theorems.hex_20.hex_67.Thm_YM247_torus_minimal_area

set_option maxRecDepth 200000
open YM247

theorem solution (L R T : Nat) (hR : 2 * R ≤ L) (hT : 2 * T ≤ L) :
    16 * (R * T) ≤ 16 * (L * L) := by
  have h := torus_minimal_area L R T hR hT
  omega
