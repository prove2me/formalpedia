-- Prove2me | Definitions.hex_e7.hex_00.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Colour
-- name    : NetworkEquilibriumCLS_LinearNash_FGHS22Colour
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:22:35.10646+00:00
-- url     : https://prove2.me/theorems/e700bc96-1be7-56f2-8856-9274ce346afe
-- title:
--   Value regimes and grid-point labels (FGHS22 §4.1.2)
-- statement:
--   The value regimes of the FGHS22 grid construction. The construction works on the grid $G=\{0,1,\dots,N\}^2$, and each grid point $(x,y)$ is labelled by a colour and an arrow. The colour fixes the value of $f$:
--
--   $$\begin{aligned}\text{red}&: x-y+4N+20, & \text{orange}&: -x-y+4N+10, & \text{black}&: x+y,\\ \text{green}&: -x-y-10, & \text{blue}&: x-y-2N-20.\end{aligned}$$
--
--   The arrow is one of left, right, up or down. It gives the direction of steepest descent $-\nabla f$ at the point, with length $\delta=1/2$.
--
--   At every grid point the regimes are ordered red $>$ orange $>$ black $>$ green $>$ blue, with gaps of at least $10$. The colour exchange green $\leftrightarrow$ orange, blue $\leftrightarrow$ red (black fixed) is the colour transformation used for PLS-Labyrinth B.
--
--   The file also fixes a 5-bit code of a label (3 bits for the colour, 2 for the arrow) and its decoder. The corner data of a labelled grid point consist of its regime value and its prescribed gradient.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.1.2 (value regimes, p.26), Section 4.1.4 (colour transformation for case B, p.36), Section 4.2 (arrows as gradients with δ = 1/2, p.40)

import Mathlib
import Definitions.hex_d9.hex_2e.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Bicubic

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

/-- The five value regimes of FGHS22 §4.1.2. -/
inductive Colour where
  | red | orange | black | green | blue
  deriving DecidableEq, Repr

/-- Value of a grid point `(X, Y)` of `{0, …, N}²` in a value regime (FGHS22 §4.1.2):
red `x − y + 4N + 20`, orange `−x − y + 4N + 10`, black `x + y`, green `−x − y − 10`,
blue `x − y − 2N − 20`. -/
def Colour.val : Colour → ℤ → ℤ → ℤ → ℤ
  | .red, N, X, Y => X - Y + 4 * N + 20
  | .orange, N, X, Y => -X - Y + 4 * N + 10
  | .black, _, X, Y => X + Y
  | .green, _, X, Y => -X - Y - 10
  | .blue, N, X, Y => X - Y - 2 * N - 20

/-- The colour exchange used for PLS-Labyrinth B (FGHS22 §4.1.4): green ↔ orange,
blue ↔ red, black fixed. -/
def Colour.swap : Colour → Colour
  | .red => .blue
  | .orange => .green
  | .black => .black
  | .green => .orange
  | .blue => .red

/-- Corner data of a grid point with colour and arrow `p` at position `(X, Y)` on the grid of
size `N`: the regime value and the prescribed gradient (`δ = 1/2`). -/
noncomputable def ptCorner (p : Colour × Arrow) (N X Y : ℤ) : Corner :=
  mkCorner (p.1.val N X Y : ℝ) p.2

/-- Three-bit code of a colour. -/
def colourCode : Colour → List Bool
  | .red => [false, false, false]
  | .orange => [false, false, true]
  | .black => [false, true, false]
  | .green => [false, true, true]
  | .blue => [true, false, false]

/-- Two-bit code of an arrow. -/
def arrowCode : Arrow → List Bool
  | .left => [false, false]
  | .right => [false, true]
  | .up => [true, false]
  | .down => [true, true]

/-- Five-bit code of a grid-point label (colour, arrow). -/
def ptCode (p : Colour × Arrow) : List Bool := colourCode p.1 ++ arrowCode p.2

/-- Decoder of `ptCode` (unused codes decode to black/left). -/
def ptDecode (w : List Bool) : Colour × Arrow :=
  (match w.getD 0 false, w.getD 1 false, w.getD 2 false with
    | false, false, false => .red
    | false, false, true => .orange
    | false, true, true => .green
    | true, false, false => .blue
    | _, _, _ => .black,
   match w.getD 3 false, w.getD 4 false with
    | false, false => .left
    | false, true => .right
    | true, false => .up
    | true, true => .down)

theorem ptDecode_ptCode (p : Colour × Arrow) : ptDecode (ptCode p) = p := by
  obtain ⟨c, a⟩ := p
  cases c <;> cases a <;> rfl

theorem ptCode_length (p : Colour × Arrow) : (ptCode p).length = 5 := by
  obtain ⟨c, a⟩ := p
  cases c <;> cases a <;> rfl

end NetworkEquilibriumCLS.LinearNash.FGHS22


