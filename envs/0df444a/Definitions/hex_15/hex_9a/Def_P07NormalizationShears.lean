-- Prove2me | Definitions.hex_15.hex_9a.Def_P07NormalizationShears
-- name    : P07NormalizationShears
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T16:45:26.753257+00:00
-- url     : https://prove2.me/theorems/159ad2d7-1f19-5b78-97fa-74a575f57c64
-- title:
--   Elementary shear normalization for eight-variable four-form coefficients
-- statement:
--   An explicit ordered sequence of elementary coefficient shears with a fixed four-variable anchor.
-- source:
--   P07 rank-spectrum analysis: normal-form reduction underlying research event P07:v3:20261205T103030Z:01; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07FourForm.Normalize

abbrev Field := ZMod 2
abbrev Support := Finset (Fin 8)

def A : Support := {0, 1, 2, 3}

def shear (g : Support → Field) (a b : Fin 8) (c : Field) : Support → Field :=
  fun s => if b ∈ s ∧ a ∉ s then g s + c * g (insert a (s.erase b)) else g s
def steps : List (Fin 8 × Fin 8) :=
  [(0,4),(1,4),(2,4),(3,4),
   (0,5),(1,5),(2,5),(3,5),
   (0,6),(1,6),(2,6),(3,6),
   (0,7),(1,7),(2,7),(3,7)]

def normalize (g : Support → Field) : Support → Field :=
  steps.foldl (fun h p => shear h p.1 p.2 (g (insert p.2 (A.erase p.1)))) g

end P07FourForm.Normalize


