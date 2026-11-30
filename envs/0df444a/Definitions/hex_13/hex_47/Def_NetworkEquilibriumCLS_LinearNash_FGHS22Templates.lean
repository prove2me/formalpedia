-- Prove2me | Definitions.hex_13.hex_47.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Templates
-- name    : NetworkEquilibriumCLS_LinearNash_FGHS22Templates
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:40:03.581753+00:00
-- url     : https://prove2.me/theorems/1347ed94-8495-5a80-8f67-c1727064006b
-- title:
--   Gadget templates of the FGHS22 grid construction (Figs. 8–12, 16)
-- statement:
--   The gadget templates of the FGHS22 grid construction for the reduction Either-Solution(End-of-Line, Iter) $\le$ KKT (Theorem 4.1 of the source).
--
--   Each grid point of the construction carries a **colour** (black, green, orange, blue, red), which selects its value regime, and an **arrow** (left, right, up, down), which gives the direction of steepest descent $-\nabla f$. A *template* is a table of such labels on a square of grid points.
--
--   1. The big-square templates $G1,\dots,G6$ (green path pieces: horizontal, vertical, turning up, turning right, source, sink) and $O1,\dots,O6$ (orange path pieces) are $9\times 9$ tables on the points $\{0,\dots,8\}^2$, as in Figures 8 and 9.
--   2. The crossing templates $G7$ and $O7$ are $17\times17$ tables on $\{0,\dots,16\}^2$, as in Figure 10.
--   3. The environment templates $E1$ (standard), $E2$ (left boundary) and the origin square $S = B(1,1)$ are $9\times 9$ tables, as in Figures 11 and 12.
--   4. The medium-square templates $LA1,\dots,LA6$ of PLS-Labyrinth A are $5\times5$ tables, as in Figure 16.
--   5. $LAX2$ is the $6\times10$ window around the intersection of the green and orange paths at the origin of PLS-Labyrinth A, as in Figure 16(h).
--
--   A big square of side $K$ is obtained from its template by stretching the region away from the central row and column.
--
--   **Formalization Note.** The tables are transcribed mechanically from the authors' published template file `all-templates.yaml` (github.com/jfearnley/PPADPLS), which accompanies the computer-assisted verification of the source. A table is a list of rows: row $y$ lists the labels of the points $x = 0, 1, \dots$. The abbreviation `kL` stands for (black, left); `g`, `o`, `b`, `r` are green, orange, blue, red; `R`, `U`, `D` are right, up, down.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.1.3 (Figures 8–12, pp. 27–33) and Section 4.1.4 (Figure 16, pp. 35–37); templates from github.com/jfearnley/PPADPLS all-templates.yaml

import Mathlib
import Definitions.hex_e7.hex_00.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Colour

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

/-! Gadget templates of the FGHS22 grid construction, transcribed mechanically from the authors'
template file `all-templates.yaml` (github.com/jfearnley/PPADPLS). A point label `kL` means
colour black (k), arrow left (L); g = green, o = orange, b = blue, r = red; R/U/D = right/up/down. -/

abbrev bL : Colour × Arrow := (.blue, .left)
abbrev bU : Colour × Arrow := (.blue, .up)
abbrev gR : Colour × Arrow := (.green, .right)
abbrev gU : Colour × Arrow := (.green, .up)
abbrev kL : Colour × Arrow := (.black, .left)
abbrev kD : Colour × Arrow := (.black, .down)
abbrev oR : Colour × Arrow := (.orange, .right)
abbrev oU : Colour × Arrow := (.orange, .up)

/-- Template G1 (horizontal green path), FGHS22 Fig. 8; row `y` lists the points `x = 0, …, 8`. -/
def tG1 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [gU, gU, gU, gU, gU, gU, gU, gU, gU],
    [gR, gR, gR, gR, gR, gR, gR, gR, gR],
    [kD, kD, kD, kD, kD, kD, kD, kD, kD],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL]]

/-- Template G2 (vertical green path), FGHS22 Fig. 8; row `y` lists the points `x = 0, …, 8`. -/
def tG2 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL]]

/-- Template G3 (green path turning up), FGHS22 Fig. 8; row `y` lists the points `x = 0, …, 8`. -/
def tG3 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [gU, gU, gU, gU, gU, gU, kL, kL, kL],
    [gR, gR, gR, gR, gR, gU, kL, kL, kL],
    [kD, kD, kD, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL]]

/-- Template G4 (green path turning right), FGHS22 Fig. 8; row `y` lists the points `x = 0, …, 8`. -/
def tG4 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, gU, gU, gU],
    [kL, kL, kL, kD, gR, gR, gR, gR, gR],
    [kL, kL, kL, kD, kD, kD, kD, kD, kD],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL]]

/-- Template G5 (green path source), FGHS22 Fig. 8; row `y` lists the points `x = 0, …, 8`. -/
def tG5 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, gU, gU, gU, gU, gU],
    [kL, kL, kL, kL, gR, gR, gR, gR, gR],
    [kL, kL, kL, kL, kD, kD, kD, kD, kD],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL]]

/-- Template G6 (green path sink), FGHS22 Fig. 8; row `y` lists the points `x = 0, …, 8`. -/
def tG6 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kD, gR, gU, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL]]

/-- Template G7 (crossing of green paths), FGHS22 Fig. 10; row `y` lists the points `x = 0, …, 16`. -/
def tG7 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kL, kL, kL, kL, kD, gR, gU, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kD, gR, gU, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kD, gR, gU, gU, gU, gU, gU, gU, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kD, gR, gR, gR, gR, gR, gR, gU, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kD, kD, kD, kD, kD, kD, gR, gU, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL, kL, kL, kL, kD, gR, gU, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL, kL, kL, kL, kD, gR, gU, kL, kL],
    [gU, gU, gU, gU, gU, gU, gU, gU, gU, gU, kL, kL, kD, gR, gU, gU, gU],
    [gR, gR, gR, gR, gR, gR, gR, gR, gR, gU, kL, kL, kD, gR, gR, gR, gR],
    [kD, kD, kD, kD, kD, kD, kD, kD, gR, gU, kL, kL, kD, kD, kD, kD, kD],
    [kL, kL, kL, kL, kL, kL, kL, kD, gR, gU, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kD, gR, gU, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kD, gR, gU, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kD, gR, gU, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kD, gR, gU, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kD, gR, gU, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kD, gR, gU, kL, kL, kL, kL, kL, kL, kL]]

/-- Template O1 (horizontal orange path), FGHS22 Fig. 9; row `y` lists the points `x = 0, …, 8`. -/
def tO1 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kD, kD, kD, kD, kD, kD, kD, kD, kD],
    [oR, oR, oR, oR, oR, oR, oR, oR, oR],
    [oU, oU, oU, oU, oU, oU, oU, oU, oU],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL]]

/-- Template O2 (vertical orange path), FGHS22 Fig. 9; row `y` lists the points `x = 0, …, 8`. -/
def tO2 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL]]

/-- Template O3 (orange path turning down), FGHS22 Fig. 9; row `y` lists the points `x = 0, …, 8`. -/
def tO3 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kD, kD, kD],
    [kL, kL, kL, oU, oR, oR, oR, oR, oR],
    [kL, kL, kL, oU, oU, oU, oU, oU, oU],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL]]

/-- Template O4 (orange path turning left), FGHS22 Fig. 9; row `y` lists the points `x = 0, …, 8`. -/
def tO4 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kD, kD, kD, kD, kD, kD, kL, kL, kL],
    [oR, oR, oR, oR, oR, kD, kL, kL, kL],
    [oU, oU, oU, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL]]

/-- Template O5 (orange path source), FGHS22 Fig. 9; row `y` lists the points `x = 0, …, 8`. -/
def tO5 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kD, kD, kD, kD, kD, kL, kL, kL, kL],
    [oR, oR, oR, oR, oR, kL, kL, kL, kL],
    [oU, oU, oU, oU, oU, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL]]

/-- Template O6 (orange path sink), FGHS22 Fig. 9; row `y` lists the points `x = 0, …, 8`. -/
def tO6 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL],
    [kL, kL, kL, oU, oR, kD, kL, kL, kL]]

/-- Template O7 (crossing of orange paths), FGHS22 Fig. 10; row `y` lists the points `x = 0, …, 16`. -/
def tO7 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kL, kL, kL, kL, oU, oR, kD, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, oU, oR, kD, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, oU, oR, kD, kD, kD, kD, kD, kD, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, oU, oR, oR, oR, oR, oR, oR, kD, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, oU, oU, oU, oU, oU, oU, oR, kD, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL, kL, kL, kL, oU, oR, kD, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL, kL, kL, kL, oU, oR, kD, kL, kL],
    [kD, kD, kD, kD, kD, kD, kD, kD, kD, kD, kL, kL, oU, oR, kD, kD, kD],
    [oR, oR, oR, oR, oR, oR, oR, oR, oR, kD, kL, kL, oU, oR, oR, oR, oR],
    [oU, oU, oU, oU, oU, oU, oU, oU, oR, kD, kL, kL, oU, oU, oU, oU, oU],
    [kL, kL, kL, kL, kL, kL, kL, oU, oR, kD, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, oU, oR, kD, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, oU, oR, kD, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, oU, oR, kD, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, oU, oR, kD, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, oU, oR, kD, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, oU, oR, kD, kL, kL, kL, kL, kL, kL, kL]]

/-- Template E1 (standard environment), FGHS22 Fig. 11/12; row `y` lists the points `x = 0, …, 8`. -/
def tE1 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL, kL, kL, kL, kL]]

/-- Template E2 (left-boundary environment), FGHS22 Fig. 11/12; row `y` lists the points `x = 0, …, 8`. -/
def tE2 : List (List (Colour × Arrow)) :=
  [[kD, kL, kL, kL, kL, kL, kL, kL, kL],
    [kD, kL, kL, kL, kL, kL, kL, kL, kL],
    [kD, kL, kL, kL, kL, kL, kL, kL, kL],
    [kD, kL, kL, kL, kL, kL, kL, kL, kL],
    [kD, kL, kL, kL, kL, kL, kL, kL, kL],
    [kD, kL, kL, kL, kL, kL, kL, kL, kL],
    [kD, kL, kL, kL, kL, kL, kL, kL, kL],
    [kD, kL, kL, kL, kL, kL, kL, kL, kL],
    [kD, kL, kL, kL, kL, kL, kL, kL, kL]]

/-- Template S (origin big square B(1,1)), FGHS22 Fig. 11/12; row `y` lists the points `x = 0, …, 8`. -/
def tS : List (List (Colour × Arrow)) :=
  [[gU, kL, kL, kL, kL, kL, kL, kL, kL],
    [gU, kL, kL, kL, kL, kL, kL, kL, kL],
    [gU, kL, kL, kL, kL, kL, kL, kL, kL],
    [gU, gU, gU, gU, gU, gU, gU, gU, gU],
    [gR, gR, gR, gR, gR, gR, gR, gR, gR],
    [kD, kD, kD, kD, kD, kD, kD, kD, kD],
    [kD, kL, kL, kL, kL, kL, kL, kL, kL],
    [kD, kL, kL, kL, kL, kL, kL, kL, kL],
    [kD, kL, kL, kL, kL, kL, kL, kL, kL]]

/-- Medium-square template LA1 (orange-blue path traversing), FGHS22 Fig. 16; 5×5 points. -/
def tLA1 : List (List (Colour × Arrow)) :=
  [[kL, oU, bU, bL, kL],
    [kL, oU, bU, bL, kL],
    [kL, oU, bU, bL, kL],
    [kL, oU, bU, bL, kL],
    [kL, oU, bU, bL, kL]]

/-- Medium-square template LA2 (orange-blue path sink), FGHS22 Fig. 16; 5×5 points. -/
def tLA2 : List (List (Colour × Arrow)) :=
  [[kL, oU, bU, bL, kL],
    [kL, oU, bU, bL, kL],
    [kL, oU, bU, bL, kL],
    [kL, kL, kL, kL, kL],
    [kL, kL, kL, kL, kL]]

/-- Medium-square template LA3 (blue path traversing), FGHS22 Fig. 16; 5×5 points. -/
def tLA3 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kL, kL],
    [bL, bL, bL, bL, bL],
    [bL, bL, bL, bL, bL],
    [bL, bL, bL, bL, bL],
    [kL, kL, kL, kL, kL]]

/-- Medium-square template LA4 (orange-blue path turning, start of blue path), FGHS22 Fig. 16; 5×5 points. -/
def tLA4 : List (List (Colour × Arrow)) :=
  [[kL, oU, bU, bL, kL],
    [bL, oU, bU, bL, kL],
    [bL, bU, bU, bL, kL],
    [bL, bL, bL, bL, kL],
    [kL, kL, kL, kL, kL]]

/-- Medium-square template LA5 (blue path merging into orange-blue path), FGHS22 Fig. 16; 5×5 points. -/
def tLA5 : List (List (Colour × Arrow)) :=
  [[kL, oU, bU, bL, kL],
    [kL, oU, bU, bL, bL],
    [kL, oU, bU, bL, bL],
    [kL, oU, bU, bL, bL],
    [kL, oU, bU, bL, kL]]

/-- Medium-square template LA6 (blue path restarting after a crossing), FGHS22 Fig. 16; 5×5 points. -/
def tLA6 : List (List (Colour × Arrow)) :=
  [[kL, kL, kL, kL, kL],
    [bL, bL, bL, kL, kL],
    [bL, bL, bL, kL, kL],
    [bL, bL, bL, kL, kL],
    [kL, kL, kL, kL, kL]]

/-- Template LAX2 (origin of PLS-Labyrinth A: intersection of the green and orange paths), FGHS22 Fig. 16(h); 6 × 10 points. -/
def tLAX2 : List (List (Colour × Arrow)) :=
  [[kL, kL, kD, gR, gU, kL],
    [kL, kL, kD, gR, gU, kL],
    [kD, kD, kD, gR, gU, kL],
    [oR, oR, oR, gR, gU, kL],
    [oU, oU, oU, gU, gU, kL],
    [kL, kL, oU, bU, bL, kL],
    [bL, bL, oU, bU, bL, kL],
    [bL, bL, bU, bU, bL, kL],
    [bL, bL, bL, bL, bL, kL],
    [kL, kL, kL, kL, kL, kL]]

end NetworkEquilibriumCLS.LinearNash.FGHS22


