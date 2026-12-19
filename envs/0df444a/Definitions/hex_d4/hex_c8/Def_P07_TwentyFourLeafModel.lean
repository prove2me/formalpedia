-- Prove2me | Definitions.hex_d4.hex_c8.Def_P07_TwentyFourLeafModel
-- name    : P07_TwentyFourLeafModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:29:13.86359+00:00
-- url     : https://prove2.me/theorems/d4c81b62-6122-514d-9e5b-7ecca7c6b4ca
-- title:
--   A nine-bit Boolean function and an explicit parity tree with coordinate deletion
-- statement:
--   Defines a binary tree with Boolean leaves and natural-number masks, parity evaluation on the current word, deletion of the highest selected bit after each query, recursive mask validity, a leaf count, the function f and the concrete tree witness.
-- source:
--   P07 explicit witness, LeafWitness.lean: P13B.leaves_eq and P13B.witness_correct, with an additional recursive mask-validity check.

import Lean

namespace P13B

inductive Tree where
  | leaf (b : Bool)
  | node (q : Nat) (zero one : Tree)
  deriving Repr

def removeBit (x i : Nat) : Nat :=
  (x / 2^(i+1))*2^i + x % 2^i

def parityOn (x q : Nat) : Bool :=
  (List.range 9).foldl (fun s i => xor s (x.testBit i && q.testBit i)) false

def evaluate : Tree → Nat → Bool
  | .leaf b, _ => b
  | .node q l r, x =>
      let y := removeBit x (Nat.log2 q)
      if parityOn x q then evaluate r y else evaluate l y

def countLeaves : Tree → Nat
  | .leaf _ => 1
  | .node _ l r => countLeaves l + countLeaves r

def f (x : Nat) : Bool :=
  xor
    (xor (x.testBit 0)
      (if x.testBit 1 then x.testBit 3 && x.testBit 4
       else x.testBit 5 && x.testBit 6))
    (x.testBit 2 && x.testBit 7 && x.testBit 8)

def witness : Tree := (.node 2 (.node 2 (.node 8 (.node 1 (.leaf false) (.leaf true)) (.node 9 (.leaf false) (.leaf true))) (.node 8 (.node 16 (.node 1 (.leaf false) (.leaf true)) (.node 17 (.leaf false) (.leaf true))) (.node 16 (.node 9 (.leaf false) (.leaf true)) (.node 25 (.leaf false) (.leaf true))))) (.node 2 (.node 2 (.node 1 (.leaf false) (.leaf true)) (.node 3 (.leaf false) (.leaf true))) (.node 2 (.node 16 (.node 1 (.leaf false) (.leaf true)) (.node 17 (.leaf false) (.leaf true))) (.node 16 (.node 3 (.leaf false) (.leaf true)) (.node 19 (.leaf false) (.leaf true))))))

def valid : Tree → Nat → Bool
  | .leaf _, _ => true
  | .node q l r, n =>
      decide (0 < q ∧ Nat.log2 q < n) && valid l (n - 1) && valid r (n - 1)

def Statement : Prop :=
  countLeaves witness = 24 ∧ valid witness 9 = true ∧
  ∀ x : Fin 512, evaluate witness x.val = f x.val

end P13B


