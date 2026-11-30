-- Prove2me | Definitions.hex_de.hex_40.Def_ContiguousCake597_Approximate_HDPL
-- name    : ContiguousCake597_Approximate_HDPL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:05:54.551395+00:00
-- url     : https://prove2.me/theorems/de409820-b238-4644-961d-b70b8fb722e0
-- title:
--   Integer piecewise-linear StrongSperner labeling of a 3D colouring
-- statement:
--   Let $C$ be a 3D Sperner colouring with sides $L_i$. Its piecewise-linear refinement with factor $64$ is the StrongSperner instance on $\prod_i[1,64L_i+1]$ defined as follows.
--
--   Assign to colour $c$ the direction $\mathrm{dir}(0)=-(1,1,1)$ for red and $\mathrm{dir}(c)=e_{c-1}$ otherwise. For a fine point $y$, set
--   $$G(y)=\sum_{u=0}^{63}\mathrm{dir}\big(C(\lfloor (y+u\mathbf 1)/64\rfloor)\big)\in\mathbb Z^3,$$
--   which is $64$ times the Kuhn piecewise-linear interpolation of the colour directions. The label of $x$ in coordinate $i$ is $+1$ if and only if $x_i=1$ or $G_i(x-\mathbf 1)>0$.
--
--   The coarse point of $x$ is $\min(\lfloor (x_i-1)/64\rfloor, L_i-1)$ in each coordinate.
-- source:
--   Kawase–Roy–Sanpui STOC 2027 #597 §3 cites PPAD-hardness of threshold games (Deligkas–Fearnley–Hollender–Melissourgos, arXiv:2209.15149, Thm 4.23, via StrongSperner §3.1–3.2); this chain proves it directly from End-of-Line

import Definitions.hex_00.hex_1b.Def_ContiguousCake597_Approximate_HDTypes

namespace ContiguousCake597.Approximate.HD

/-- Integer colour directions: `dir 0 = -(1,1,1)`, `dir (i+1) = e_i`. -/
def dirZ (c : Fin 4) (i : Fin 3) : ℤ :=
  if c.val = 0 then -1 else if c.val = i.val + 1 then 1 else 0

/-- Kuhn vertex at level `u` of the fine point `y`. -/
def plQ (y : Fin 3 → ℕ) (u : ℕ) : Fin 3 → ℕ := fun j => (y j + u) / 64

/-- `G(y) = 64 · g(y)` (integer PL interpolation of the colour directions). -/
def plG (C : ColInst) (y : Fin 3 → ℕ) (i : Fin 3) : ℤ :=
  ((List.range 64).map (fun u => dirZ (C.col (plQ y u)) i)).sum

def plLab (C : ColInst) : (Fin 3 → ℕ) → Fin 3 → Bool :=
  fun x i => decide (x i = 1) || decide (0 < plG C (fun j => x j - 1) i)

def plSS (C : ColInst) : SSInst where
  N := 3
  w := fun i => 64 * C.L i + 1
  lab := plLab C

def plCoarse (C : ColInst) (x : Fin 3 → ℕ) : Fin 3 → ℕ := fun i => min ((x i - 1) / 64) (C.L i - 1)

end ContiguousCake597.Approximate.HD


