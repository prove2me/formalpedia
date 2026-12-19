-- Prove2me | Definitions.hex_26.hex_34.Def_P06_AllOrdersGroupedSelectorExactBitDefinition
-- name    : P06_AllOrdersGroupedSelectorExactBitDefinition
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T13:23:19.758554+00:00
-- url     : https://prove2.me/theorems/26345df2-e959-5d36-8930-0375f7d9d762
-- title:
--   All-orders selector exact degree, multilinear uniqueness, and bit stream
-- statement:
--   Refines the public grouped/native/DAG model with an exact degree-n first-failure representative, degree-at-most-n multilinear representations for every position, uniqueness within the multilinear class, and an explicitly decodable Bool gate stream with an actual bit-length bound.
-- source:
--   P06 selector-order research artifacts and the published P06_AllOrdersGroupedSelectorNativeCompleteDefinition; no runtime or originality claim.

import Definitions.hex_06.hex_10.Def_P06_AllOrdersGroupedSelectorNativeCompleteDefinition
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Digits.Lemmas

set_option autoImplicit false

noncomputable section

namespace SelectorExactDegree

abbrev F₂ := ZMod 2
abbrev PointPoly (n : Nat) := MvPolynomial (Fin n) F₂

def boolAsF₂Sum (b : Bool) : F₂ := if b then 1 else 0

def assignmentProp {n : Nat} (x : Fin n → Bool) (j : Nat) : Prop :=
  ∃ h : j < n, x ⟨j, h⟩ = true

def singletonFactor {n : Nat} (w : Fin n → Bool) (i : Fin n) : PointPoly n :=
  if w i then MvPolynomial.X i else 1 + MvPolynomial.X i

def singletonPolynomial {n : Nat} (w : Fin n → Bool) : PointPoly n :=
  ∏ i : Fin n, singletonFactor w i

def cubeInterpolation {n : Nat} (f : (Fin n → Bool) → F₂) : PointPoly n :=
  ∑ x : Fin n → Bool, MvPolynomial.C (f x) * singletonPolynomial x

end SelectorExactDegree

namespace SelectorBitPacking

open SelectorNativeLinearIPS

inductive Gate where
  | input (index : Nat)
  | addition (left right : Nat)
  deriving BEq, DecidableEq, Repr

/-- Least-significant-bit-first binary digits; zero is the empty word. -/
def naturalBits (n : Nat) : List Bool :=
  (Nat.digits 2 n).map (fun d => d == 1)

def bitsNatural (bits : List Bool) : Nat :=
  Nat.ofDigits 2 (bits.map fun b => if b then 1 else 0)

/-- Each data bit has a leading one; a zero prefix ends the frame. -/
def frame (bits : List Bool) : List Bool :=
  bits.flatMap (fun b => [true, b]) ++ [false]

def readFrame : List Bool → Option (List Bool × List Bool)
  | false :: tail => some ([], tail)
  | true :: b :: tail =>
      match readFrame tail with
      | none => none
      | some (bits, rest) => some (b :: bits, rest)
  | _ => none

def encodeNaturals : List Nat → List Bool
  | [] => [false]
  | n :: ns => true :: (frame (naturalBits n) ++ encodeNaturals ns)

def decodeNaturalsAux : Nat → List Bool → Option (List Nat)
  | 0, _ => none
  | _ + 1, [false] => some []
  | fuel + 1, true :: tail =>
      match readFrame tail with
      | none => none
      | some (bits, rest) => (decodeNaturalsAux fuel rest).map (fun ns => bitsNatural bits :: ns)
  | _, _ => none

def decodeNaturals (bits : List Bool) : Option (List Nat) :=
  decodeNaturalsAux bits.length bits

def gateNaturals : List Gate → List Nat
  | [] => []
  | .input i :: gs => 0 :: i :: gateNaturals gs
  | .addition l r :: gs => 1 :: l :: r :: gateNaturals gs

def readGates : List Nat → Option (List Gate)
  | [] => some []
  | 0 :: i :: rest => (readGates rest).map (fun gs => .input i :: gs)
  | 1 :: l :: r :: rest => (readGates rest).map (fun gs => .addition l r :: gs)
  | _ => none

def encodeGates (gs : List Gate) : List Bool :=
  encodeNaturals (gateNaturals gs)

def decodeGates (bits : List Bool) : Option (List Gate) :=
  (decodeNaturals bits).bind readGates

def selectorGates (n : Nat) : List Gate :=
  (SelectorNativeLinearIPS.inputGateIds (2 * n)).map Gate.input ++
    (SelectorNativeLinearIPS.addGateList (2 * n)).map
      (fun g => Gate.addition g.left g.right)

end SelectorBitPacking

/-- Exact-degree, multilinear interpolation, and an actually decodable bit
    stream refine the previously public grouped/native/DAG proposition.  The
    length statements are finite combinatorial bit-length bounds only; no
    running-time or polynomial-time encoding theorem is claimed here. -/
structure P06_AllOrdersGroupedSelectorExactBitDefinition
    (n : Nat) (hn : 2 ≤ n) (π : Equiv.Perm (Fin (2 * n))) : Prop where
  previous : SelectorNativeLinearIPS.P06_AllOrdersGroupedSelectorNativeCompleteDefinition n hn π
  exactDegreeSelector :
    ∃ p : Fin (2 * n), ∃ W : SelectorExactDegree.PointPoly n,
      SelectorClauseOrder.corePosition hn π p ∧
      (∀ x : Fin n → Bool,
        SelectorOrder.firstFailureAt (SelectorClauseOrder.passAt hn π) p
            (SelectorExactDegree.assignmentProp x) ↔
          MvPolynomial.eval (fun j => SelectorPolynomial.boolAsF₂Sum (x j)) W = 1) ∧
      MvPolynomial.totalDegree W = n
  allPositionsMultilinearRepresentable :
    ∀ p : Fin (2 * n), ∃ W : SelectorExactDegree.PointPoly n,
      (∀ x : Fin n → Bool,
        SelectorOrder.firstFailureAt (SelectorClauseOrder.passAt hn π) p
            (SelectorExactDegree.assignmentProp x) ↔
          MvPolynomial.eval (fun j => SelectorPolynomial.boolAsF₂Sum (x j)) W = 1) ∧
      MvPolynomial.totalDegree W ≤ n ∧
      (∀ i, MvPolynomial.degreeOf i W ≤ 1)
  allPositionsHaveUniqueMultilinearRepresentation :
    ∀ p : Fin (2 * n), ∃! W : SelectorExactDegree.PointPoly n,
      (∀ x : Fin n → Bool,
        SelectorOrder.firstFailureAt (SelectorClauseOrder.passAt hn π) p
            (SelectorExactDegree.assignmentProp x) ↔
          MvPolynomial.eval (fun j => SelectorPolynomial.boolAsF₂Sum (x j)) W = 1) ∧
      (∀ i, MvPolynomial.degreeOf i W ≤ 1)
  selectorStreamDecodes :
    SelectorBitPacking.decodeGates
        (SelectorBitPacking.encodeGates (SelectorBitPacking.selectorGates n)) =
      some (SelectorBitPacking.selectorGates n)
  selectorStreamBitLengthBound :
    (SelectorBitPacking.encodeGates (SelectorBitPacking.selectorGates n)).length ≤
      1 + (3 * (4 * n - 1)) * (2 * Nat.clog 2 (4 * n) + 2)

end


