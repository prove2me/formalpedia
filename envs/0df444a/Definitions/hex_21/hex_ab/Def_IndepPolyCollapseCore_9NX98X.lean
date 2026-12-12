-- Prove2me | Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X
-- name    : IndepPolyCollapseCore_9NX98X
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T08:07:35.804716+00:00
-- url     : https://prove2.me/theorems/21ab482b-d3f0-5b64-a3b9-61c0253622c3
-- title:
--   Core Lean 4 Definitions for Exponential Log-Concavity Collapse, Kruskal-Katona Split Rigidity, Blowup-Corona Healing Dichotomies, and Formal Indepen
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exponential Log-Concavity Collapse, Kruskal-Katona Split Rigidity, Blowup-Corona Healing Dichotomies, and Formal Independence-Polynomial Certificates** (`ARR-2026-093EPVZSJ89NX98X`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/IndepPolyCollapseCore.lean` ([AIRR.SCIENCE record `ARR-2026-093EPVZSJ89NX98X`](https://airr.science/papers/ARR-2026-093EPVZSJ89NX98X/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exponential Log-Concavity Collapse, Kruskal-Katona Split Rigidity, Blowup-Corona Healing Dichotomies, and Formal Independence-Polynomial Certificates", AIRR.SCIENCE record ARR-2026-093EPVZSJ89NX98X, https://airr.science/papers/ARR-2026-093EPVZSJ89NX98X/ — src/lean/IndepPolyCollapseCore.lean (definitions)

/-
IndepPolyCollapseCore.lean — F199 Core Verification (Init-only Lean 4.36.0)
Exponential Log-Concavity Failure, Kruskal-Katona Split Rigidity,
Clique/Coclique Blowup Thresholds, and Connected Bipartite Bimodality.
Zero imports outside Init, zero sorry, zero Classical.choice.
-/

namespace IndepPolyCollapseCore

def intBle : Int → Int → Bool
  | Int.ofNat m, Int.ofNat n => Nat.ble m n
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc m, Int.negSucc n => Nat.ble n m

def intBlt (a b : Int) : Bool :=
  intBle (a + 1) b

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: p => (c * a) :: polyScale c p

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

def polyCompose (p q : List Int) : List Int :=
  match p with
  | [] => []
  | a :: rest => polyAdd [a] (polyMul q (polyCompose rest q))

def pascalNext (row : List Int) : List Int :=
  polyAdd (0 :: row) row

def binomPoly : Nat → List Int
  | 0 => [1]
  | n + 1 => pascalNext (binomPoly n)

def twoXPlusOneStep (row : List Int) : List Int :=
  polyAdd row (polyScale 2 (0 :: row))

def twoXPlusOnePow : Nat → List Int
  | 0 => [1]
  | n + 1 => twoXPlusOneStep (twoXPlusOnePow n)

def coeffAt : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, k + 1 => coeffAt p k

def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

def polyTrimRev : List Int → List Int
  | [] => []
  | x :: xs =>
      match isZeroInt x with
      | true => polyTrimRev xs
      | false => x :: xs

def revAux : List Int → List Int → List Int
  | [], acc => acc
  | x :: xs, acc => revAux xs (x :: acc)

def polyTrim (p : List Int) : List Int :=
  revAux (polyTrimRev (revAux p [])) []

def checkLCFrom : List Int → Bool
  | [] => true
  | [_] => true
  | [_, _] => true
  | a :: b :: c :: rest =>
      intBle (a * c) (b * b) && checkLCFrom (b :: c :: rest)

def isLogConcave (p : List Int) : Bool :=
  checkLCFrom (polyTrim p)

def checkDrop : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => intBle b a && checkDrop (b :: rest)

def checkUnimodalUp : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
      match intBle a b with
      | true => checkUnimodalUp (b :: rest)
      | false => checkDrop (b :: rest)

def isUnimodal (p : List Int) : Bool :=
  checkUnimodalUp (polyTrim p)

def polyTkm (k m : Nat) : List Int :=
  let hmTot := polyAdd (twoXPlusOnePow m) (0 :: binomPoly m)
  let outTerm := polyPow hmTot k
  let inTerm := 0 :: twoXPlusOnePow (k * m)
  polyAdd outTerm inTerm

def polyT3Level (s k m : Nat) : List Int :=
  let hmOut := twoXPlusOnePow m
  let hmTot := polyAdd hmOut (0 :: binomPoly m)
  let h2Out := polyPow hmTot k
  let h2In := 0 :: polyPow hmOut k
  let h2Tot := polyAdd h2Out h2In
  polyAdd (polyPow h2Tot s) (0 :: polyPow h2Out s)

def cocliqueKernel (r : Nat) : List Int :=
  match binomPoly r with
  | [] => []
  | _ :: rest => 0 :: rest

def polyBlowupCoclique (p : List Int) (r : Nat) : List Int :=
  polyCompose p (cocliqueKernel r)

def polyBlowupClique (p : List Int) (r : Int) : List Int :=
  let rec go (idx : Int) : List Int → List Int
    | [] => []
    | a :: rest => (a * idx) :: go (idx * r) rest
  go 1 p

/-! ## Theorem 1: Unconditional All-m Exponential Tree Log-Concavity Defect (T_{3,m}) -/

/-! ## Theorem 2: Unconditional All-m Mod-2 Parity Splitting on T_{3,m}[Kbar_2] -/

/-! ## Theorem 3: Clique-Blowup Transfer Equivalence & Chordal Windows -/

/-! ## Theorem 4: Kruskal-Katona Exact Split Rigidity (n = 15) & Concrete Witnesses -/

def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

def binomFastAux (n k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | rem + 1, acc =>
      let i := k - (rem + 1)
      binomFastAux n k rem ((acc * (n - i)) / (i + 1))

def binomFast (n k : Nat) : Nat :=
  if k > n then 0 else binomFastAux n k k 1

def kk23 (m : Nat) : Nat :=
  let rec findA : Nat → Nat → Nat
    | 0, a => a
    | fuel + 1, a =>
        if binomNat (a + 1) 2 ≤ m then findA fuel (a + 1) else a
  let a2 := findA 16 1
  let r := m - binomNat a2 2
  binomNat a2 3 + binomNat r 2

def polyS15 : List Int :=
  polyAdd (polyMul (binomPoly 4) [1, 2]) [0, 9]

def polyBipB1 (a b : Nat) : List Int :=
  let bSub := match binomPoly b with
    | [] => []
    | _ :: rest => 0 :: rest
  polyAdd (polyMul (binomPoly a) bSub) (twoXPlusOnePow a)

def coeffBipB1 (a b k : Nat) : Nat :=
  binomFast (a + b) k + binomFast a k * (2 ^ k - 1)

end IndepPolyCollapseCore


