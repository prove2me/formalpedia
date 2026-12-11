-- Prove2me | Definitions.hex_54.hex_63.Def_DynApproxIdx_Main_NativeDyadicQuantum
-- name    : DynApproxIdx_Main_NativeDyadicQuantum
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:22:17.080598+00:00
-- url     : https://prove2.me/theorems/5463cdd1-c660-5278-bdf1-7d69ce4c1cc6
-- title:
--   Compute the factorial-sized build step quota without large intermediate powers
-- statement:
--   The native initializer computes a rounded factorial work factor in linear time in the edit budget. Its values fit a polynomial in the fixed scale.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Mathlib.Analysis.Complex.Exponential

namespace DynApproxIdx.Main.NativeDyadicQuantum
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def rounded (factor : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (factor*rounded factor i+i)/(i+1)

def advance := Cmd.seq (.set 21 ((reg 22*reg 21+reg 20-1)/reg 20)) (.set 20 (reg 20+1))
def loop := Cmd.whileLt (reg 20) (reg 0+1) advance
def program (A : ℕ) := Cmd.seq (FixedScaleController.setAll [(20,1),(21,1),(22,Expr.lit A*reg 3)]) loop
def regs : List ℕ := [20,21,22]

def Numeric : Prop :=
  (∀ factor j : ℕ,2*j ≤ factor →
    factor^j ≤ rounded factor j*j.factorial ∧
    (rounded factor j+1)*j.factorial ≤ 2*factor^j) ∧
  ∀ (A s k : ℕ),2 ≤ A → 1 ≤ k → 2^k ≤ s →
    let L:=Real.logb 2 s
    let h:=Nat.clog 2 s
    (rounded (A*h) k : ℝ) ≤ 2*((2*(A : ℝ))^k*L^k/(k.factorial : ℝ)) ∧
    ∀j≤k,rounded (A*h) j+1 ≤ 2*s^(4*A)

def Native : Prop :=
  (∀ (R A h k : ℕ) (s : NatState),1 < R → A < R → h < R → A*h < R → k+2 < R →
    (∀j≤k,rounded (A*h) j < R) → s.mem 0=k → s.mem 3=h →
    ∃ d,BEval R (program A) s (3*k+4) d ∧ d.mem 21=rounded (A*h) k ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j∉regs → d.mem j=s.mem j) ∧
  ∀ A,(program A).room

def Spec := Numeric ∧ Native
end DynApproxIdx.Main.NativeDyadicQuantum


