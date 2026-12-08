-- Prove2me | Definitions.hex_2c.hex_1d.Def_ZSZLPCodes_LPCode
-- name    : ZSZLPCodes_LPCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:28.779459+00:00
-- url     : https://prove2.me/theorems/2c1d9f8f-69b7-56d7-9ff3-84f51a10b543
-- title:
--   The lifted/balanced-product (ZSZ-LP) code: (1) with $A=L[a]$, $B=L[b]$, $C=R[c]$, $D=R[d]$
-- statement:
--   For a group $G$ and $a,b,c,d\in\mathbb F_2[G]$, the balanced product of $H_{\mathrm{left}}=(L[a]\ L[b])$ and $H_{\mathrm{right}}=(R[c]\ R[d])$ is the five-block code (1) with
--   $$A=L[a],\quad B=L[b],\quad C=R[c],\quad D=R[d]\qquad\text{(eq. (13))}.$$
--   The paper takes $G$ to be a ZSZ group; the definition is stated for every group. Left and right regular representations commute, so this is always a CSS code.
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Section 2.4, eqs. (12)–(13), pp. 13–14

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_8b.hex_e1.Def_ZSZLPCodes_FiveBlock

namespace ZSZLPCodes

/-!
# The lifted/balanced-product (ZSZ-LP) code

arXiv:2607.27644v1, Section 2.4, eqs. (12)–(13) (pp. 13–14).

The balanced product of `H_left = (L[a] L[b])` and `H_right = (R[c] R[d])` is the five-block code
(1) with `A = L[a]`, `B = L[b]`, `C = R[c]`, `D = R[d]` (eq. (13)), over any group `G`
(the paper's `G` is a ZSZ group).
-/

variable {G : Type*} [Group G]

/-- `H_X` of the lifted-product code: (1a) with `A = L[a]`, `B = L[b]`, `C = R[c]`, `D = R[d]`. -/
def lpHX (a b c d : GA G) : Matrix (Fin 2 × G) (Fin 5 × G) (ZMod 2) :=
  fiveBlockHX (leftReg a) (leftReg b) (rightReg c) (rightReg d)

/-- `H_Z` of the lifted-product code: (1b) with `A = L[a]`, `B = L[b]`, `C = R[c]`, `D = R[d]`. -/
def lpHZ (a b c d : GA G) : Matrix (Fin 2 × G) (Fin 5 × G) (ZMod 2) :=
  fiveBlockHZ (leftReg a) (leftReg b) (rightReg c) (rightReg d)

end ZSZLPCodes


