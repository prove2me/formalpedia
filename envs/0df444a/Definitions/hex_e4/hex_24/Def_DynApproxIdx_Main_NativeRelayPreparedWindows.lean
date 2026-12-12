-- Prove2me | Definitions.hex_e4.hex_24.Def_DynApproxIdx_Main_NativeRelayPreparedWindows
-- name    : DynApproxIdx_Main_NativeRelayPreparedWindows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T05:17:38.496032+00:00
-- url     : https://prove2.me/theorems/e4247586-288a-5df4-8698-171ce3ee230f
-- title:
--   Copy two prepared text-patch arrays into disjoint RAM windows
-- statement:
--   Given two prepared arrays in a word RAM and non-overlapping destination windows that avoid both sources, execute two bounded array copies. Both new windows contain their respective arrays, both original sources remain intact, input/output are unchanged, and the total cost is three times the combined array lengths plus ten commands.
-- source:
--   Derived from the prepared-text patch buffers in the dynamic approximate text index update construction.

import Theorems.hex_02.hex_b4.Thm_DynApproxIdx_Main_native_copy_catalog_references

namespace DynApproxIdx.Main.NativeRelayPreparedWindows
open RangeTree.RAM NativeNumericFormation
open RangeTree.RAM.Expr (reg)

def bindCopy (src len dst : ℕ) :=
  Cmd.seq (.set 8 (.lit src))
    (.seq (.set 9 (.lit len))
      (.seq (.set 60 (.lit dst)) NativeCopyCatalogReferences.program))

def program (src₁ dst₁ : ℕ) (xs : List ℕ) (src₂ dst₂ : ℕ) (ys : List ℕ) :=
  Cmd.seq (bindCopy src₁ xs.length dst₁) (bindCopy src₂ ys.length dst₂)

def Spec : Prop :=
  ∀ (R src₁ dst₁ src₂ dst₂ : ℕ) (xs ys : List ℕ) (s : NatState),
    128 ≤ src₁ → 128 ≤ dst₁ → 128 ≤ src₂ → 128 ≤ dst₂ →
    src₁ + xs.length < R → dst₁ + xs.length < R → src₂ + ys.length < R → dst₂ + ys.length < R →
    (src₁ + xs.length ≤ dst₁ ∨ dst₁ + xs.length ≤ src₁) →
    (src₂ + ys.length ≤ dst₂ ∨ dst₂ + ys.length ≤ src₂) →
    (dst₁ + xs.length ≤ dst₂ ∨ dst₂ + ys.length ≤ dst₁) →
    (dst₁ + xs.length ≤ src₂ ∨ src₂ + ys.length ≤ dst₁) →
    (dst₂ + ys.length ≤ src₁ ∨ src₁ + xs.length ≤ dst₂) →
    wordsAt s.mem src₁ xs → wordsAt s.mem src₂ ys →
    (∀p∈xs,p<R) → (∀p∈ys,p<R) →
    ∃ d, BEval R (program src₁ dst₁ xs src₂ dst₂ ys) s
      (3*(xs.length+ys.length)+10) d ∧
      wordsAt d.mem dst₁ xs ∧ wordsAt d.mem dst₂ ys ∧
      wordsAt d.mem src₁ xs ∧ wordsAt d.mem src₂ ys ∧
      d.input=s.input ∧ d.output=s.output
end DynApproxIdx.Main.NativeRelayPreparedWindows


