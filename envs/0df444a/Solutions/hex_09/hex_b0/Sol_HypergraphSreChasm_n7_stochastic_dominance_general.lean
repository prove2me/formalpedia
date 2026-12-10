-- Prove2me | solution 1 for HypergraphSreChasm.n7_stochastic_dominance_general
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:50:16.483954+00:00
-- url     : https://prove2.me/submissions/5978a5ec-8501-4f77-b8f4-dcfbe3c5bd1d

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution
    (c0A c2A c4A c6A c0B c2B c4B c6B x : Int)
    (hsumA : c0A + c2A + c4A + c6A = 127)
    (hsumB : c0B + c2B + c4B + c6B = 127) :
    (c0B + c2B * x + c4B * x * x + c6B * x * x * x)
      - (c0A + c2A * x + c4A * x * x + c6A * x * x * x)
      = ((c2A + c4A + c6A) - (c2B + c4B + c6B)) * (1 - x)
        + ((c4A + c6A) - (c4B + c6B)) * x * (1 - x)
        + (c6A - c6B) * x * x * (1 - x) := by
  have hc0 : c0B - c0A = (c2A - c2B) + (c4A - c4B) + (c6A - c6B) := by omega
  have ht2 : (c2A + c4A + c6A) - (c2B + c4B + c6B) = (c2A - c2B) + (c4A - c4B) + (c6A - c6B) := by omega
  have ht4 : (c4A + c6A) - (c4B + c6B) = (c4A - c4B) + (c6A - c6B) := by omega
  have h1 : (c0B + c2B * x + c4B * x * x + c6B * x * x * x)
      - (c0A + c2A * x + c4A * x * x + c6A * x * x * x)
      = (c0B - c0A) - (c2A - c2B) * x - (c4A - c4B) * x * x - (c6A - c6B) * x * x * x := by
    grind
  rw [h1, hc0, ht2, ht4]
  generalize c2A - c2B = d2
  generalize c4A - c4B = d4
  generalize c6A - c6B = d6
  grind
