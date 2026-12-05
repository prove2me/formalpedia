-- Prove2me | Definitions.hex_fc.hex_5d.Def_P07MixedGrid
-- name    : P07MixedGrid
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T15:53:29.774263+00:00
-- url     : https://prove2.me/theorems/fc5d8f71-3af1-500c-9ff6-0c1e1c234e69
-- title:
--   Mixed-pair symplectic pivot coordinates for four-forms over F2
-- statement:
--   Mixed pairs and their four symplectic pivot coordinates in an eight-variable four-form pairing.
-- source:
--   P07 research event P07:v3:20261205T103030Z:01, rank-ten mixed-block factorization; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
import Definitions.hex_c6.hex_fe.Def_P07SymplecticGrid
import Mathlib.Data.Fin.VecNotation
set_option autoImplicit false

namespace P07FourForm.Gram

def ab : Fin 4 → Fin 4 → Pair :=
  ![![⟨{0, 4}, by decide⟩, ⟨{0, 5}, by decide⟩, ⟨{0, 6}, by decide⟩, ⟨{0, 7}, by decide⟩],
    ![⟨{1, 4}, by decide⟩, ⟨{1, 5}, by decide⟩, ⟨{1, 6}, by decide⟩, ⟨{1, 7}, by decide⟩],
    ![⟨{2, 4}, by decide⟩, ⟨{2, 5}, by decide⟩, ⟨{2, 6}, by decide⟩, ⟨{2, 7}, by decide⟩],
    ![⟨{3, 4}, by decide⟩, ⟨{3, 5}, by decide⟩, ⟨{3, 6}, by decide⟩, ⟨{3, 7}, by decide⟩]]

/-- Coordinates of a mixed pair in the four-dimensional symplectic pivot grid. -/
def coordinates (g : Finset (Fin 8) → ZMod 2) (a b : Fin 4) : P07Segre.FourSpace :=
  ![pairing g (ab a b) (ab 1 1), pairing g (ab a b) (ab 1 0),
    pairing g (ab a b) (ab 0 1), pairing g (ab a b) (ab 0 0)]


end P07FourForm.Gram


