-- Prove2me | Definitions.hex_d9.hex_2e.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Bicubic
-- name    : NetworkEquilibriumCLS_LinearNash_FGHS22Bicubic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:56:39.169143+00:00
-- url     : https://prove2.me/theorems/d92ec80a-eeb3-4397-904e-c8180df0a8a3
-- title:
--   Bicubic interpolation on a small grid square (FGHS22 §4.2)
-- statement:
--   Bicubic interpolation inside one small square of the grid, as used by Fearnley–Goldberg–Hollender–Savani to extend a function given on grid points to a continuously differentiable function.
--
--   A small square has corners at local coordinates $(0,0),(0,1),(1,0),(1,1)$. Each corner carries a value $f$ and partial derivatives $f_x,f_y$; the mixed derivative $f_{xy}$ is set to $0$. With the cubic Hermite basis
--
--   $$h_{v,0}(t)=2t^3-3t^2+1,\quad h_{v,1}(t)=-2t^3+3t^2,\quad h_{s,0}(t)=t^3-2t^2+t,\quad h_{s,1}(t)=t^3-t^2,$$
--
--   the interpolant is
--
--   $$f(x,y)=\sum_{i,j\in\{0,1\}}\Big(f_{ij}\,h_{v,i}(x)h_{v,j}(y)+(f_x)_{ij}\,h_{s,i}(x)h_{v,j}(y)+(f_y)_{ij}\,h_{v,i}(x)h_{s,j}(y)\Big),$$
--
--   which is exactly the polynomial $\sum_{i,j=0}^3 a_{ij}x^iy^j$ of Equations (3)–(4) of the source. The definition also gives its partial derivatives $\partial_x f,\partial_y f$ (Equation (5)).
--
--   A grid point carries one of four arrows (left, right, up, down) for the direction of steepest descent $-\nabla f$, with length multiplier $\delta=1/2$. For example, an arrow pointing left means $f_x=1/2$ and $f_y=0$, and an arrow pointing up means $f_x=0$ and $f_y=-1/2$.
--
--   The predicate `Good` says that the square contains no $\varepsilon$-stationary point for $\varepsilon=1/100$: at every point of $[0,1]^2$ some partial derivative exceeds $\varepsilon$ in absolute value. The three transformations used in the source to group symmetric squares are also defined: reflection in $y=1/2$, reflection in the diagonal $y=x$, and negation.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.2 (Equations (3)–(5), p.40–41) and proof of Lemma 4.3 (p.43–44)

import Mathlib

noncomputable section

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

/-- Cubic Hermite basis on `[0,1]`: `hv0`/`hv1` carry the value at `0`/`1`,
`hs0`/`hs1` carry the slope at `0`/`1`. -/
def hv0 (t : ℝ) : ℝ := 2 * t ^ 3 - 3 * t ^ 2 + 1
def hv1 (t : ℝ) : ℝ := -2 * t ^ 3 + 3 * t ^ 2
def hs0 (t : ℝ) : ℝ := t ^ 3 - 2 * t ^ 2 + t
def hs1 (t : ℝ) : ℝ := t ^ 3 - t ^ 2

/-- Derivatives of the Hermite basis. -/
def dhv0 (t : ℝ) : ℝ := 6 * t ^ 2 - 6 * t
def dhv1 (t : ℝ) : ℝ := -6 * t ^ 2 + 6 * t
def dhs0 (t : ℝ) : ℝ := 3 * t ^ 2 - 4 * t + 1
def dhs1 (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t

/-- Data at one corner of a small square: the value `f` and the partial derivatives `fx`, `fy`
(the mixed derivative `fxy` is always `0` in FGHS22 §4.2). -/
structure Corner where
  v : ℝ
  gx : ℝ
  gy : ℝ

/-- A small square with its corners at local coordinates `(0,0)`, `(0,1)`, `(1,0)`, `(1,1)`. -/
structure Sq where
  c00 : Corner
  c01 : Corner
  c10 : Corner
  c11 : Corner

/-- Bicubic interpolation (FGHS22 Eq. (3)–(4) with `fxy = 0`), in tensor Hermite form. -/
def Sq.f (s : Sq) (x y : ℝ) : ℝ :=
  s.c00.v * hv0 x * hv0 y + s.c01.v * hv0 x * hv1 y + s.c10.v * hv1 x * hv0 y +
    s.c11.v * hv1 x * hv1 y +
  (s.c00.gx * hs0 x * hv0 y + s.c01.gx * hs0 x * hv1 y + s.c10.gx * hs1 x * hv0 y +
    s.c11.gx * hs1 x * hv1 y) +
  (s.c00.gy * hv0 x * hs0 y + s.c01.gy * hv0 x * hs1 y + s.c10.gy * hv1 x * hs0 y +
    s.c11.gy * hv1 x * hs1 y)

/-- `∂f/∂x` of the bicubic interpolation (FGHS22 Eq. (5)). -/
def Sq.fx (s : Sq) (x y : ℝ) : ℝ :=
  s.c00.v * dhv0 x * hv0 y + s.c01.v * dhv0 x * hv1 y + s.c10.v * dhv1 x * hv0 y +
    s.c11.v * dhv1 x * hv1 y +
  (s.c00.gx * dhs0 x * hv0 y + s.c01.gx * dhs0 x * hv1 y + s.c10.gx * dhs1 x * hv0 y +
    s.c11.gx * dhs1 x * hv1 y) +
  (s.c00.gy * dhv0 x * hs0 y + s.c01.gy * dhv0 x * hs1 y + s.c10.gy * dhv1 x * hs0 y +
    s.c11.gy * dhv1 x * hs1 y)

/-- `∂f/∂y` of the bicubic interpolation (FGHS22 Eq. (5)). -/
def Sq.fy (s : Sq) (x y : ℝ) : ℝ :=
  s.c00.v * hv0 x * dhv0 y + s.c01.v * hv0 x * dhv1 y + s.c10.v * hv1 x * dhv0 y +
    s.c11.v * hv1 x * dhv1 y +
  (s.c00.gx * hs0 x * dhv0 y + s.c01.gx * hs0 x * dhv1 y + s.c10.gx * hs1 x * dhv0 y +
    s.c11.gx * hs1 x * dhv1 y) +
  (s.c00.gy * hv0 x * dhs0 y + s.c01.gy * hv0 x * dhs1 y + s.c10.gy * hv1 x * dhs0 y +
    s.c11.gy * hv1 x * dhs1 y)

/-- The four cardinal arrows giving the direction of steepest descent `-∇f` at a grid point. -/
inductive Arrow where
  | left | right | up | down
  deriving DecidableEq, Repr

/-- The prescribed gradient at a grid point with arrow `a`, length multiplier `δ = 1/2`:
`-∇f` points along `a`. -/
def Arrow.gx : Arrow → ℝ
  | .left => 1 / 2 | .right => -1 / 2 | .up => 0 | .down => 0
def Arrow.gy : Arrow → ℝ
  | .left => 0 | .right => 0 | .up => -1 / 2 | .down => 1 / 2

/-- A corner with value `v` and arrow `a`. -/
def mkCorner (v : ℝ) (a : Arrow) : Corner := ⟨v, a.gx, a.gy⟩

/-- No `ε`-stationary point inside the closed square (`ε = 1/100`, ℓ∞ form): at every point some
partial derivative exceeds `ε` in absolute value. -/
def Sq.Good (s : Sq) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 1 / 100 < |s.fx x y| ∨ 1 / 100 < |s.fy x y|

/-- Reflection in the axis `y = 1/2`. -/
def Sq.reflY (s : Sq) : Sq :=
  ⟨⟨s.c01.v, s.c01.gx, -s.c01.gy⟩, ⟨s.c00.v, s.c00.gx, -s.c00.gy⟩,
   ⟨s.c11.v, s.c11.gx, -s.c11.gy⟩, ⟨s.c10.v, s.c10.gx, -s.c10.gy⟩⟩

/-- Reflection in the diagonal `y = x`. -/
def Sq.swap (s : Sq) : Sq :=
  ⟨⟨s.c00.v, s.c00.gy, s.c00.gx⟩, ⟨s.c10.v, s.c10.gy, s.c10.gx⟩,
   ⟨s.c01.v, s.c01.gy, s.c01.gx⟩, ⟨s.c11.v, s.c11.gy, s.c11.gx⟩⟩

/-- Negation of values and arrows. -/
def Sq.neg (s : Sq) : Sq :=
  ⟨⟨-s.c00.v, -s.c00.gx, -s.c00.gy⟩, ⟨-s.c01.v, -s.c01.gx, -s.c01.gy⟩,
   ⟨-s.c10.v, -s.c10.gx, -s.c10.gy⟩, ⟨-s.c11.v, -s.c11.gx, -s.c11.gy⟩⟩

end NetworkEquilibriumCLS.LinearNash.FGHS22


