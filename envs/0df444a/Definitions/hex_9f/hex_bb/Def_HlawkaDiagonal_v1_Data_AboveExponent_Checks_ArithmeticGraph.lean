-- Prove2me | Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T03:53:28.318099+00:00
-- url     : https://prove2.me/theorems/9fbb1291-8c79-51bb-8de2-115d594b385c
-- title:
--   Arithmetic checker interface: ArithmeticGraph
-- statement:
--   The exact rational data, witness types and computational interfaces from HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph. Only the audited required interface is exported; substantive certificate facts are separate theorem items.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/ArithmeticGraph.lean; Git blob 09f63b8c804a615d714ac966450f20611f25d3c0; source SHA-256 2de7fa0957f22732e23ef3d4c9d9485b00da264859fd0e6877da51451930a0d0; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Definitions.hex_ad.hex_d4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingPowerTrace
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex

open RationalInterval VaryingPowerTrace

inductive Operation where
  | input (i : ℕ)
  | rational (q : ℚ)
  | endpoint (i : ℕ) (upper : Bool)
  | copy (i : ℕ)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)
  | divide (i j : ℕ)
  | negate (i : ℕ)
  | square (i : ℕ)
  | natPower (i m : ℕ)
  | rootHalf (i : ℕ)
  | realPower (i j : ℕ) (P N : FixedPowerWitness × FixedPowerWitness)
  | maximum (i j : ℕ)
  | minimum (i j : ℕ)

structure Node where
  operation : Operation
  bounds : RatBounds

structure NamedGuard where
  label : Fin 43
  node : ℕ

def guardStrict (label : Fin 43) : Bool :=
  ![true /- 4a_H -/,
    false /- 4a_alpha_upper -/,
    true /- 4a_g -/,
    false /- 4a_k_at_most_H -/,
    true /- 4a_m0 -/,
    true /- 4a_selected_k -/,
    false /- 4a_v_at_least_quarter -/,
    true /- 4a_v_below_1 -/,
    true /- 4a_y0 -/,
    false /- 4a_y0_at_most_1 -/,
    true /- 4b_mean_product_margin -/,
    true /- 4b_v_below_1 -/,
    true /- 4b_v_positive -/,
    false /- 5a_small_domain -/,
    true /- 5b_R0_at_Q -/,
    true /- 5b_R0_consumed -/,
    true /- 5b_distance_at_Q -/,
    true /- 5b_distance_consumed -/,
    false /- 5b_first_monotonicity -/,
    true /- 5b_second_denominator -/,
    false /- 5b_second_monotonicity -/,
    false /- C_at_most_1 -/,
    true /- cd -/,
    true /- co -/,
    true /- cw -/,
    true /- cyclic_C -/,
    true /- cyclic_PStar -/,
    true /- cyclic_a -/,
    false /- cyclic_a_at_most_1 -/,
    true /- cyclic_d -/,
    false /- cyclic_d_at_most_1 -/,
    true /- cyclic_gap_denominator -/,
    true /- cyclic_lambdaStar -/,
    true /- cyclic_nStar -/,
    true /- cyclic_u -/,
    false /- cyclic_u_at_most_1 -/,
    true /- final_M -/,
    true /- final_Z -/,
    true /- final_large_absolute_margin -/,
    true /- final_small_absolute_margin -/,
    true /- fixed_exponent_sign_bracket -/,
    false /- tau_above_0.7 -/,
    false /- tau_at_most_1 -/] label

def guardHolds (label : Fin 43) (x : ℝ) : Prop :=
  if guardStrict label then 0 < x else 0 ≤ x

def references : Operation → List ℕ
  | .input _ | .rational _ => []
  | .endpoint i _ | .copy i | .negate i | .square i | .natPower i _ | .rootHalf i => [i]
  | .add i j | .sub i j | .mul i j | .divide i j | .realPower i j _ _ |
      .maximum i j | .minimum i j => [i, j]

def referencesCheck (inputs k : ℕ) (op : Operation) : Bool :=
  (references op).all (fun i => decide (i < k)) &&
    (match op with | .input i => decide (i < inputs) | _ => true)

def readOne {α β : Type} (data : List α) (i : ℕ) (f : α → β) : Option β :=
  (data[i]?).map f

def readTwo {α β : Type} (data : List α) (i j : ℕ) (f : α → α → β) : Option β := do
  let a ← data[i]?
  let b ← data[j]?
  pure (f a b)

def natImage (I : RatBounds) (n : ℕ) : RatBounds :=
  if n = 0 then RatBounds.point 1 else
    if n % 2 = 0 then
      ⟨if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else min (I.lo ^ n) (I.hi ^ n),
        max (I.lo ^ n) (I.hi ^ n)⟩
    else ⟨I.lo ^ n, I.hi ^ n⟩

def maximumBounds (I J : RatBounds) : RatBounds := ⟨max I.lo J.lo, max I.hi J.hi⟩

def minimumBounds (I J : RatBounds) : RatBounds := ⟨min I.lo J.lo, min I.hi J.hi⟩

def primitiveBounds (inputs «prefix» : List RatBounds) (op : Operation)
    (candidate : RatBounds) : Option RatBounds :=
  match op with
  | .input i => inputs[i]?
  | .rational q => some (RatBounds.point q)
  | .endpoint i upper => readOne «prefix» i (fun I => RatBounds.point (if upper then I.hi else I.lo))
  | .copy i => «prefix»[i]?
  | .add i j => readTwo «prefix» i j RatBounds.add
  | .sub i j => readTwo «prefix» i j RatBounds.sub
  | .mul i j => readTwo «prefix» i j RatBounds.mul
  | .divide i j => do
      let I ← «prefix»[i]?
      let J ← «prefix»[j]?
      if 0 < J.lo then some (positiveDivide I J) else none
  | .negate i => readOne «prefix» i negate
  | .square i => readOne «prefix» i (fun I => natImage I 2)
  | .natPower i m => if m ≤ 16 then readOne «prefix» i (fun I => natImage I m) else none
  | .rootHalf i => do
      let I ← «prefix»[i]?
      if RationalPower.rootFence I 1 2 candidate.lo candidate.hi then some candidate else none
  | .realPower i j P N => do
      let I ← «prefix»[i]?
      let Q ← «prefix»[j]?
      if signedPowerCheck I Q P N then some (signedPowerOutput I Q P N) else none
  | .maximum i j => readTwo «prefix» i j maximumBounds
  | .minimum i j => readTwo «prefix» i j minimumBounds

def nodeCheck (inputs «prefix» : List RatBounds) (node : Node) : Bool :=
  referencesCheck inputs.length «prefix».length node.operation &&
    (match primitiveBounds inputs «prefix» node.operation node.bounds with
    | none => false
    | some raw => enclosureCheck raw node.bounds)

def checkFrom (inputs «prefix» : List RatBounds) : List Node → Bool
  | [] => true
  | node :: ns => nodeCheck inputs «prefix» node && checkFrom inputs («prefix» ++ [node.bounds]) ns

def checkGuard (bounds : List RatBounds) (g : NamedGuard) : Bool :=
  match bounds[g.node]? with
  | none => false
  | some I => validCheck I && decide (if guardStrict g.label then 0 < I.lo else 0 ≤ I.lo)

def graphCheck (inputs : List RatBounds) (nodes : List Node) (guards : List NamedGuard) : Bool :=
  (inputs.all validCheck && checkFrom inputs [] nodes) &&
    guards.all (checkGuard (nodes.map Node.bounds))

noncomputable def evalNode (inputs : List ℝ) (bounds : List RatBounds)
    («prefix» : List ℝ) (op : Operation) : Option ℝ :=
  match op with
  | .input i => inputs[i]?
  | .rational q => some (q : ℝ)
  | .endpoint i upper => do
      let _ ← «prefix»[i]?
      let I ← bounds[i]?
      pure ((if upper then I.hi else I.lo : ℚ) : ℝ)
  | .copy i => «prefix»[i]?
  | .add i j => readTwo «prefix» i j (fun x y => x + y)
  | .sub i j => readTwo «prefix» i j (fun x y => x - y)
  | .mul i j => readTwo «prefix» i j (fun x y => x * y)
  | .divide i j => readTwo «prefix» i j (fun x y => x / y)
  | .negate i => readOne «prefix» i (fun x => -x)
  | .square i => readOne «prefix» i (fun x => x ^ (2 : ℕ))
  | .natPower i m => readOne «prefix» i (fun x => x ^ m)
  | .rootHalf i => readOne «prefix» i (fun x => x ^ (1 / 2 : ℝ))
  | .realPower i j _ _ => readTwo «prefix» i j (fun x q => x ^ q)
  | .maximum i j => readTwo «prefix» i j max
  | .minimum i j => readTwo «prefix» i j min

noncomputable def evalFrom (inputs : List ℝ) (bounds : List RatBounds)
    («prefix» : List ℝ) : List Node → Option (List ℝ)
  | [] => some «prefix»
  | node :: ns => do
      let x ← evalNode inputs bounds «prefix» node.operation
      evalFrom inputs (bounds ++ [node.bounds]) («prefix» ++ [x]) ns

noncomputable def evalGraph (inputs : List ℝ) (nodes : List Node) : Option (List ℝ) :=
  evalFrom inputs [] [] nodes
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph


