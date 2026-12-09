-- Prove2me | Definitions.hex_dc.hex_40.Def_Cycbp_ChordP
-- name    : Cycbp_ChordP
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:54:26.392812+00:00
-- url     : https://prove2.me/theorems/dc403969-8409-5f90-a996-c94be74776a8
-- title:
--   Two-window invariants $\mathrm{Bip}(i)$ and $\mathrm{Hub}$ for the process on $J(k,j)$
-- statement:
--   This bundle defines the colouring-based invariants for the $C_k$-process on the cycle-plus-chord graph $J(k,j)$, where $c_x$ ($x\in\mathbb Z$, read modulo $k$) are the cycle vertices. In the module's convention $c_x$ has colour $x \bmod 2$ if $x<j/2$ and $(x-j+1)\bmod 2$ if $x>j/2$.
--
--   1. **`Wm j i x`**: $x$ lies in the two windows $W_i=[-i,i]\cup[j-i,\,j+i]$.
--   2. **`BicP j x y`** (bichromatic pair): $2x\ne j\ne 2y$ and either $x,y$ lie on the same side of $j/2$ with $x+y$ odd, or on opposite sides with $x+y+j$ even.
--   3. **`Gap j l x y`**: $\{x,y\}$ is one of the gap pairs of level $l$, namely $\{l,\,j-l\}$ or $\{-l,\,j+l\}$.
--   4. **`Bip j i x y`**: $x,y\in W_i$, the pair is bichromatic, and it is not a gap pair of level $i$ or $i-1$. `HoldsBip k j i hk` states that all such pairs are edges of $J_i$, the graph after $i$ rounds started at $J(k,j)$.
--   5. **`ZE j i y`**: $y$ is a vertex $z_q$ with $q$ even in the Step P numbering, i.e. $-i\le y\le i$ with $y+i$ even, or $j-i\le y\le j+i$ with $y+i+j+1$ even. It is declared inside the Step P section, whose standing hypotheses are $k\ge5$, $1\le i$, $2i+2\le j$, $2j+1\le k$ and `HoldsBip k j i`.
--   6. **`HubP j g x y`** (for even $j$, $g=j/2$): either one of $x,y$ equals $g$ and the other is a different point of $I_g=[-g,\,j+g]$, or $x,y\in I_g$ form a bichromatic pair other than $\{g-1,g+1\}$, $\{-g+1,\,j+g-1\}$, $\{-g,\,j+g\}$. `HoldsHub k j g hk` states that all such pairs are edges of $J_g$.
--
--   According to the module header, these invariants are used for Step P and the Hub stage of the chord theorem, and for the passage from Bip to Arc when $j\ge5$ is odd.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_f1.hex_36.Def_Cycbp_ChordA

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

/-- `x ∈ W_i`. -/
def Wm (j i : ℕ) (x : ℤ) : Prop := (-(i : ℤ) ≤ x ∧ x ≤ i) ∨ ((j : ℤ) - i ≤ x ∧ x ≤ j + i)

/-- `c_x c_y` is bichromatic (both coloured, i.e. `2x ≠ j ≠ 2y`, with different colours). -/
def BicP (j : ℕ) (x y : ℤ) : Prop :=
  (((2 * x < j ∧ 2 * y < j) ∨ ((j : ℤ) < 2 * x ∧ (j : ℤ) < 2 * y)) ∧ (x + y) % 2 = 1) ∨
  (((2 * x < j ∧ (j : ℤ) < 2 * y) ∨ ((j : ℤ) < 2 * x ∧ 2 * y < j)) ∧ (x + y + j) % 2 = 0)

/-- The gap pairs of level `l`: `c_l c_{j-l}` and `c_{-l} c_{j+l}`. -/
def Gap (j : ℕ) (l x y : ℤ) : Prop :=
  (x = l ∧ y = j - l) ∨ (y = l ∧ x = j - l) ∨ (x = -l ∧ y = j + l) ∨ (y = -l ∧ x = j + l)

/-- `Bip(i)`: the bichromatic pairs of `W_i`, except the gap pairs of levels `i` and `i - 1`. -/
def Bip (j i : ℕ) (x y : ℤ) : Prop :=
  Wm j i x ∧ Wm j i y ∧ BicP j x y ∧ ¬ Gap j i x y ∧ ¬ Gap j ((i : ℤ) - 1) x y

def HoldsBip (k j i : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, Bip j i x y → (JJ k j i).Adj (cv hk x) (cv hk y)

/-! ## Step P: certificates (hypothesis `Bip(i)`, `1 ≤ i`, `|X_i| ≥ 1`) -/

section StepP

variable (hk5 : 5 ≤ k) {j i : ℕ} (hi : 1 ≤ i) (hX : 2 * i + 2 ≤ j) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsBip k j i (by omega))

include hk5 hi hX hjh H

/-- `y = z_q` with `q` even. -/
def ZE (j i : ℕ) (y : ℤ) : Prop :=
  (-(i : ℤ) ≤ y ∧ y ≤ i ∧ (y + i) % 2 = 0) ∨ ((j : ℤ) - i ≤ y ∧ y ≤ j + i ∧ (y + i + j + 1) % 2 = 0)

end StepP

/-! ## Hub (`j` even, `g = j/2`) -/

/-- `Hub`: every pair `c_g v` with `v ∈ I_g`, and every bichromatic pair of `I_g` except
`c_{g-1} c_{g+1}`, `c_{-g+1} c_{j+g-1}`, `c_{-g} c_{j+g}`. -/
def HubP (j g : ℕ) (x y : ℤ) : Prop :=
  (x = g ∧ y ≠ g ∧ -(g : ℤ) ≤ y ∧ y ≤ j + g) ∨ (y = g ∧ x ≠ g ∧ -(g : ℤ) ≤ x ∧ x ≤ j + g) ∨
  (-(g : ℤ) ≤ x ∧ x ≤ j + g ∧ -(g : ℤ) ≤ y ∧ y ≤ j + g ∧ BicP j x y ∧
    ¬ (x = (g : ℤ) - 1 ∧ y = (g : ℤ) + 1) ∧ ¬ (y = (g : ℤ) - 1 ∧ x = (g : ℤ) + 1) ∧
    ¬ (x = -(g : ℤ) + 1 ∧ y = (j : ℤ) + g - 1) ∧ ¬ (y = -(g : ℤ) + 1 ∧ x = (j : ℤ) + g - 1) ∧
    ¬ (x = -(g : ℤ) ∧ y = (j : ℤ) + g) ∧ ¬ (y = -(g : ℤ) ∧ x = (j : ℤ) + g))

def HoldsHub (k j g : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, HubP j g x y → (JJ k j g).Adj (cv hk x) (cv hk y)

/-! ## Odd `j ≥ 5`: from Bip to Arc -/

end Cycbp


