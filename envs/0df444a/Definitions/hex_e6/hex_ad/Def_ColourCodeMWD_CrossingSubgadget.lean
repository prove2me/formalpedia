-- Prove2me | Definitions.hex_e6.hex_ad.Def_ColourCodeMWD_CrossingSubgadget
-- name    : ColourCodeMWD_CrossingSubgadget
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:08.654067+00:00
-- url     : https://prove2.me/theorems/e6ad7c91-c8df-53b1-a3b9-85cb9c75a898
-- title:
--   Multi-colour crossing subgadget (Figure 8a) and its syndrome box (Figure 9)
-- statement:
--   The multi-colour crossing subgadget of Appendix A (p. 13), transcribed from Figure 8a (p. 14) and Figure 9 (p. 15) into the bulk coordinates (middle red defect of the box at the origin; colours red $=0$, green $=1$, blue $=2$).
--
--   The *syndrome box* is the set of the ten nodes inside the rectangle: the red nodes $(-1,-1),(0,0),(1,1)$, the green nodes $(-2,0),(-1,1),(0,2)$ below them, and the green $(0,-1),(1,0)$ and blue $(-1,0),(0,1)$ nodes between them.
--
--   The subgadget's defects are the red wire $(i,i)$, $i=-4,\dots,3$, and the green defects $(-3,5),(-2,3),(-1,1)$ and $(2,-2),(4,-3),(6,-4)$. Inside the box these are three red defects in a row and one green defect at distance one below the middle one; every other defect is at distance at least two from every box node (p. 13).
-- source:
--   Walters, Turner, Minimum Weight Decoding in the Colour Code is NP-hard, arXiv:2603.04234v1, Appendix A, p. 13; Figures 8a and 9, pp. 14–15

import Mathlib
import Definitions.hex_8e.hex_f5.Def_ColourCodeMWD_Lattice

set_option autoImplicit false

namespace ColourCodeMWD

open QECDecodingHardness.AllThree

/-! # The multi-colour crossing subgadget and its syndrome box (Appendix A)

Walters–Turner, arXiv:2603.04234v1, Appendix A, p. 13; Figure 8a (p. 14) and Figure 9
(p. 15). Transcribed from 300–600 dpi renders into the bulk coordinates of `dualGraph`.
The middle red defect of the box is the origin; `(1, 0)` is the up-right neighbour,
`(0, 1)` the down-right neighbour and `(1, -1)` the upward neighbour in the figures.
Colours (`nodeColour`): `0` red, `1` green, `2` blue. -/

/-- The syndrome box (the rectangle of Figures 8a and 9): the ten nodes inside it —
three red nodes in a row `(-1,-1), (0,0), (1,1)`, the green nodes `(-2,0), (-1,1), (0,2)`
below them, and the green `(0,-1), (1,0)` and blue `(-1,0), (0,1)` nodes between them. -/
def syndromeBox : Finset Point :=
  {(-1, -1), (0, 0), (1, 1), (-2, 0), (-1, 1), (0, 2), (0, -1), (1, 0), (-1, 0), (0, 1)}

/-- The defects of the multi-colour crossing subgadget (Figure 8a): the red wire
`(i, i)` for `i = -4, …, 3` (its link nodes are `(-4,-4)` and `(3,3)`; the partner link
nodes `(-5,-5)` and `(4,4)` belong to other gadgets), and the green wire
`(-3,5), (-2,3), (-1,1)` below and `(2,-2), (4,-3), (6,-4)` above (link nodes `(-3,5)` and
`(6,-4)`; partners `(-4,7)` and `(8,-5)`). Inside the box: the three red defects
`(-1,-1), (0,0), (1,1)` and the green defect `(-1,1)`, at distance one from `(0,0)`. -/
def crossingSubgadget : Finset Point :=
  {(-4, -4), (-3, -3), (-2, -2), (-1, -1), (0, 0), (1, 1), (2, 2), (3, 3),
   (-3, 5), (-2, 3), (-1, 1), (2, -2), (4, -3), (6, -4)}

end ColourCodeMWD


