-- Prove2me | Definitions.hex_d8.hex_eb.Def_SmaleNinth_LPTraceMemory
-- name    : SmaleNinth_LPTraceMemory
-- status  : Definition
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T08:50:12.228109+00:00
-- url     : https://prove2.me/theorems/d8ebc5e1-ef07-5d11-9421-914dcc103fdb
-- title:
--   Represent the scalar and address banks in real pointer-machine memory
-- statement:
--   Use target cell $j+2$ for source scalar register $j$, with its value stored with the opposite sign. Use target cell $-j-1$ for source address register $j$, with its natural value stored as an exact real number. The initial eight pointer-machine instructions copy the dimensions from cells $0$ and $1$ to address-bank cells $-1$ and $-2$.
-- source:
--   https://prove2.me/theorems/7736c9b6-0e97-4f50-906c-6713de8274a0

import Definitions.hex_67.hex_a8.Def_OAILP_RAM_Basic
import Definitions.hex_40.hex_a1.Def_SmaleNinth_RealRAM

namespace SmaleNinth

open OAI.Optimization.LinearProgramming

/-- The source data bank uses the input cells after the two dimension cells.
The stored real is the negative of its source value. -/
def lpTraceDataCell (j : ℕ) : ℤ := (j : ℤ) + 2

/-- The source address bank uses negative cells, storing naturals as exact reals. -/
def lpTraceIndexCell (j : ℕ) : ℤ := -(j : ℤ) - 1

/-- Only the two source banks matter between instruction blocks. Scratch
registers and the two non-bank cells are unrestricted. -/
def LPTraceMemory (s : RAM.State ℝ) (u : RAMConfig) : Prop :=
  (∀ j, u.mem (lpTraceDataCell j) = -s.data j) ∧
  (∀ j, u.mem (lpTraceIndexCell j) = (s.index j : ℝ))

/-- Initialize the first two source address registers from the dimensions.
The data bank is already in place and the other address cells start at zero. -/
def lpTracePrelude : RAMProgram :=
  [.pset 0 0, .load 0 0, .pset 0 (-1), .store 0 0,
   .pset 0 1, .load 0 0, .pset 0 (-2), .store 0 0]

end SmaleNinth


