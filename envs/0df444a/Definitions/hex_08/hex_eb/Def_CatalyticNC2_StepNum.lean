-- Prove2me | Definitions.hex_08.hex_eb.Def_CatalyticNC2_StepNum
-- name    : CatalyticNC2_StepNum
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T09:42:52.264224+00:00
-- url     : https://prove2.me/theorems/08eb748d-1a44-5a20-80dd-19da2c1bd37d
-- title:
--   The stack transition of a slab on state numbers
-- statement:
--   This file gives the transition of the depth-first stack evaluation of a slab as arithmetic on state numbers, which is the form a program computes.
--
--   A stack state is a number $u$ whose binary digit $k$ is the stack bit at height $k$ from the bottom. Let leaf $i$ be read with bit $\beta$, let $h$ be the number of binary ones of $i$ (the height of the stack before the leaf) and $t$ the number of trailing ones of $i$ (the number of pops).
--
--   1. **Pops.** Put $v_0=\beta$ and, for $r=1,\dots,t$,
--   $$v_r=\mathrm{op}_{r,\lfloor i/2^r\rfloor}\bigl(\text{bit }(h-r)\text{ of }u,\ v_{r-1}\bigr).$$
--
--   2. **New state.** The new state number keeps the lowest $h-t$ bits of $u$ and has $v_t$ at bit position $h-t$:
--   $$u\bmod 2^{h-t}+v_t\cdot 2^{h-t}.$$
--
--   **Formalization Note** The number of trailing ones of $i$ is the exponent of $2$ in $i+1$. The definition is stated for all $u$ and $i$; it describes the stack evaluation when $i<2^b$ and $u$ is the number of a padded stack.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 9, proof of Theorem 1, paragraph "Depth-b slabs as ordered branching programs" (the transition at leaf $i$)

import Mathlib

namespace CatalyticNC2

/-- The value obtained after `r` pops when leaf `i` is read: start from the leaf
bit `v`; the `r`-th pop takes the waiting bit stored at bit position `h - r` of the
state number `u` (the stack has height `h`, its top is at position `h - 1`) and
applies the node operation `op r (i / 2 ^ r)` to it and the current value. -/
def popsNum (op : ℕ → ℕ → Bool → Bool → Bool) (i h u : ℕ) : ℕ → Bool → Bool
  | 0, v => v
  | r + 1, v => op (r + 1) (i / 2 ^ (r + 1)) (u.testBit (h - (r + 1))) (popsNum op i h u r v)

/-- The stack transition of leaf `i` on state numbers. With `h` the number of
binary ones of `i` (the height of the stack before the leaf) and `t` the number of
trailing ones of `i`, the new state keeps the lowest `h - t` bits of `u` and puts
the value after `t` pops at bit position `h - t`. -/
def stepNum (op : ℕ → ℕ → Bool → Bool → Bool) (i : ℕ) (bit : Bool) (u : ℕ) : ℕ :=
  u % 2 ^ ((Nat.digits 2 i).sum - padicValNat 2 (i + 1)) +
    (if popsNum op i (Nat.digits 2 i).sum u (padicValNat 2 (i + 1)) bit then
      2 ^ ((Nat.digits 2 i).sum - padicValNat 2 (i + 1)) else 0)

end CatalyticNC2


