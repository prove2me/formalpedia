-- Prove2me | Definitions.hex_6d.hex_71.Def_ContiguousCake597_Approximate_HDBase
-- name    : ContiguousCake597_Approximate_HDBase
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:24:13.995997+00:00
-- url     : https://prove2.me/theorems/6d714f67-396b-49f1-8288-39a163f9dd38
-- title:
--   3D Sperner colouring of a line graph by framed tubes
-- statement:
--   This file defines a 3D Sperner colouring $C_G$ of the grid $[0,24V+5]^2\times[0,21]$ built from a line graph $G$ on $\{0,\dots,V-1\}$.
--
--   **Routing.** Each edge $u\to v$ is routed in the coarse lattice $\mathbb Z^3$ by six axis-parallel segments, from the port $O_u=(6u+1,1,1)$ to the port $O_v$. A lead connects $(0,0,0)$ to $O_0$. Distinct routes are vertex-disjoint, except that consecutive routes share their port.
--
--   **Frames.** Every segment carries a frame: a choice of side for each of the two cross-section axes. Frames are given in closed form and are carried around turns by a fixed sign rule.
--
--   **Colouring.** Coarse points are blown up with spacing $4$. A fine point inside the tube of a segment along axis $j$ with frame $\beta$ gets colour $1+\max\{i\ne j: p_i=\text{marked}(a_i,\beta_i)\}$, or $1+j$ if that set is empty. Turns use an explicit table. All other points get the boundary colours or red.
--
--   Each colour is computed with at most a constant number of successor/predecessor look-ups in $G$.
-- source:
--   Construction of a 3D Sperner/Brouwer colouring from an End-of-Line graph in the spirit of Chen–Deng (2009) and Daskalakis–Goldberg–Papadimitriou (2009) (tube embedding of the line graph), as referenced in DFHM arXiv:2209.15149 Remark 3; cited chain in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_00.hex_1b.Def_ContiguousCake597_Approximate_HDTypes

namespace ContiguousCake597.Approximate.HD

namespace HB

/-- Frame of a lattice edge along axis `j`: signs (`true` = +1) for the two other axes,
the smaller one first. -/
abbrev Frame := Bool × Bool

/-- The smaller axis other than `j`. -/
def loOther (j : Fin 3) : Fin 3 := if j = 0 then 1 else 0

/-- Sign of axis `i ≠ j` in the frame `f` of a `j`-edge. -/
def fb (j : Fin 3) (f : Frame) (i : Fin 3) : Bool := if i = loOther j then f.1 else f.2

/-- Marked offset (in box offsets `r = p - a + 3`): `a - 1 ↦ 2` for sign −1, `a ↦ 3` for +1. -/
def mk (b : Bool) : ℕ := if b then 3 else 2

/-- Tube colour of a `j`-edge with frame `f`: `1 + max {i ≠ j | r i marked}`, else `1 + j`. -/
def tube (j : Fin 3) (f : Frame) (r : Fin 3 → ℕ) : Fin 4 :=
  if j ≠ 2 ∧ r 2 = mk (fb j f 2) then 3
  else if j ≠ 1 ∧ r 1 = mk (fb j f 1) then 2
  else if j ≠ 0 ∧ r 0 = mk (fb j f 0) then 1
  else j.succ

/-- The third axis. -/
def third (j k : Fin 3) : Fin 3 := if j ≠ 0 ∧ k ≠ 0 then 0 else if j ≠ 1 ∧ k ≠ 1 then 1 else 2

/-- Block colour at a turn: `j`-edge frame `fj`, `k`-edge frame `fk`, `sk` = direction of the
`k`-neighbour (`true` = +). -/
def turnCol (j k : Fin 3) (sk : Bool) (fj fk : Frame) (r : Fin 3 → ℕ) : Fin 4 :=
  if r (third j k) = mk (fb j fj (third j k)) then (third j k).succ
  else if fb j fj k = sk then
    (if ¬ r j = mk (fb k fk j) ∧ r k = mk (fb j fj k) then k.succ else j.succ)
  else
    (if r j = mk (fb k fk j) ∧ ¬ r k = mk (fb j fj k) then j.succ else k.succ)

/-- Local type of a lattice point: optional frames of the six incident lattice edges
(`xn` = edge to `A - e_0`, `xp` = edge to `A + e_0`, ...). -/
structure Ty where
  xn : Option Frame
  xp : Option Frame
  yn : Option Frame
  yp : Option Frame
  zn : Option Frame
  zp : Option Frame
  deriving DecidableEq, Repr

def Ty.get (t : Ty) (j : Fin 3) (d : Bool) : Option Frame :=
  if j = 0 then (if d then t.xp else t.xn)
  else if j = 1 then (if d then t.yp else t.yn)
  else (if d then t.zp else t.zn)

/-- Present slots in the order xn, xp, yn, yp, zn, zp: (axis, direction, frame). -/
def Ty.slots (t : Ty) : List (Fin 3 × Bool × Frame) :=
  (t.xn.map (fun f => ((0 : Fin 3), false, f))).toList ++
  (t.xp.map (fun f => ((0 : Fin 3), true, f))).toList ++
  (t.yn.map (fun f => ((1 : Fin 3), false, f))).toList ++
  (t.yp.map (fun f => ((1 : Fin 3), true, f))).toList ++
  (t.zn.map (fun f => ((2 : Fin 3), false, f))).toList ++
  (t.zp.map (fun f => ((2 : Fin 3), true, f))).toList

/-- Colour inside the block of a lattice point of type `t`. -/
def blockCol (t : Ty) (r : Fin 3 → ℕ) : Fin 4 :=
  match t.slots with
  | [(j, _, f)] => tube j f r
  | [(j, _, f), (k, sk, g)] => if j = k then tube j f r else turnCol j k sk f g r
  | _ => 0

/-- Colour from the gap pattern `g` (coordinates in a gap between blocks), the frames `pe` of the
lattice edges crossing the gaps, the block type `t` and the in-block offsets `r`. -/
def lcore (g : Fin 3 → Bool) (pe : Fin 3 → Option Frame) (t : Ty) (r : Fin 3 → ℕ) : Fin 4 :=
  match g 0, g 1, g 2 with
  | false, false, false => blockCol t r
  | true, false, false => (pe 0).elim 0 (fun f => tube 0 f r)
  | false, true, false => (pe 1).elim 0 (fun f => tube 1 f r)
  | false, false, true => (pe 2).elim 0 (fun f => tube 2 f r)
  | _, _, _ => 0

/-! ## Lattice routing (lead + six segments per edge `u → v`, ports `(6w+1,1,1)`) -/

/-- Frame of the x-edge `(x,y,z) — (x+1,y,z)`, if it exists. -/
def edgeX (G : LineGraph) (x y z : ℕ) : Option Frame :=
  if x = 0 ∧ y = 0 ∧ z = 0 then some (false, false)
  else if z = 4 ∧ y % 6 = 4 then
    (G.prv (y / 6)).bind (fun u =>
      if min (6 * u + 1) (6 * (y / 6) + 4) ≤ x ∧ x < max (6 * u + 1) (6 * (y / 6) + 4)
      then some (false, decide (y / 6 < u)) else none)
  else if y = 1 ∧ z = 1 ∧ (x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3) then
    (if (G.prv (x / 6)).isSome then some (true, false) else none)
  else none

/-- Frame of the y-edge `(x,y,z) — (x,y+1,z)`, if it exists. -/
def edgeY (G : LineGraph) (x y z : ℕ) : Option Frame :=
  if x = 1 ∧ y = 0 ∧ z = 0 then some (false, false)
  else if z = 1 ∧ x % 6 = 1 ∧ 1 ≤ y then
    (G.nxt (x / 6)).bind (fun v => if y < 6 * v + 4 then some (false, false) else none)
  else if z = 1 ∧ x % 6 = 4 ∧ 1 ≤ y then
    (if (G.prv (x / 6)).isSome ∧ y < x then some (true, false) else none)
  else none

/-- Frame of the z-edge `(x,y,z) — (x,y,z+1)`, if it exists. -/
def edgeZ (G : LineGraph) (x y z : ℕ) : Option Frame :=
  if x = 1 ∧ y = 1 ∧ z = 0 then some (false, false)
  else if x % 6 = 1 ∧ y % 6 = 4 ∧ 1 ≤ z ∧ z < 4 then
    (if G.nxt (x / 6) = some (y / 6) then some (false, false) else none)
  else if x % 6 = 4 ∧ y = x ∧ 1 ≤ z ∧ z < 4 then
    (if (G.prv (x / 6)).isSome then some (true, false) else none)
  else none

def edge (G : LineGraph) (j : Fin 3) (x y z : ℕ) : Option Frame :=
  if j = 0 then edgeX G x y z else if j = 1 then edgeY G x y z else edgeZ G x y z

/-- Local type of the lattice point `(x,y,z)`. -/
def typ (G : LineGraph) (x y z : ℕ) : Ty where
  xn := if x = 0 then none else edgeX G (x - 1) y z
  xp := edgeX G x y z
  yn := if y = 0 then none else edgeY G x (y - 1) z
  yp := edgeY G x y z
  zn := if z = 0 then none else edgeZ G x y (z - 1)
  zp := edgeZ G x y z

/-- Is coordinate `t` of a fine point in a gap (between two blocks)? -/
def isGap (t : ℕ) : Bool := decide (t % 4 = 0 ∨ t % 4 = 3)

/-- Lattice coordinate of a fine coordinate: lower end of the gap, or the block index. -/
def latC (gap : Bool) (t : ℕ) : ℕ := if gap then (t + 1) / 4 - 1 else t / 4

/-- Frame of the lattice edge along `i` whose prism could contain `p`. -/
def gapEdge (G : LineGraph) (p : Fin 3 → ℕ) (i : Fin 3) : Option Frame :=
  edge G i (latC (decide (i = 0)) (p 0)) (latC (decide (i = 1)) (p 1)) (latC (decide (i = 2)) (p 2))

/-- The colouring (rules 1–5 of HARD_DESIGN §2). -/
def colAt (G : LineGraph) (L : Fin 3 → ℕ) (p : Fin 3 → ℕ) : Fin 4 :=
  if p 2 = 0 then 3 else if p 1 = 0 then 2 else if p 0 = 0 then 1
  else if p 0 = L 0 ∨ p 1 = L 1 ∨ p 2 = L 2 then 0
  else lcore (fun i => isGap (p i)) (gapEdge G p) (typ G (p 0 / 4) (p 1 / 4) (p 2 / 4))
    (fun i => p i % 4 + 1)

def baseL (G : LineGraph) : Fin 3 → ℕ := fun i => if i = 2 then 21 else 24 * G.V + 5

end HB

def baseCol (G : LineGraph) : ColInst where
  L := HB.baseL G
  col := HB.colAt G (HB.baseL G)

end ContiguousCake597.Approximate.HD


