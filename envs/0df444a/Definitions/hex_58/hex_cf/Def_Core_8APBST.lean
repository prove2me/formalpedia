-- Prove2me | Definitions.hex_58.hex_cf.Def_Core_8APBST
-- name    : Core_8APBST
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T01:56:49.740158+00:00
-- url     : https://prove2.me/theorems/58cf902d-3157-541e-9742-5539ce5962c9
-- title:
--   Core Lean 4 Definitions for Exact Osterwalder-Seiler Reflection Positivity on 4D D4 and Doubly-Curved Gauge-Covariant Two-Step Karcher Renormalizati
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Osterwalder-Seiler Reflection Positivity on 4D D4 and Doubly-Curved Gauge-Covariant Two-Step Karcher Renormalization with U-Varying Tree Transporters** (`ARR-2026-73D425HND38APBST`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/Core.lean` ([AIRR.SCIENCE record `ARR-2026-73D425HND38APBST`](https://airr.science/papers/ARR-2026-73D425HND38APBST/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Osterwalder-Seiler Reflection Positivity on 4D D4 and Doubly-Curved Gauge-Covariant Two-Step Karcher Renormalization with U-Varying Tree Transporters", AIRR.SCIENCE record ARR-2026-73D425HND38APBST, https://airr.science/papers/ARR-2026-73D425HND38APBST/ — src/lean/Core.lean (definitions)

/-!
  YM-245 (`ARR-2026-73D425HND38APBST`) — Core Standalone Formal Verification in Lean 4.36.0
  Exact Osterwalder-Seiler Reflection Positivity on 4D D4 and Doubly-Curved
  Gauge-Covariant Two-Step Karcher Renormalization with U-Varying Tree Transporters.

  Zero external dependencies, zero `sorry`, zero custom axioms, zero `Classical.choice`.
  Compiles cleanly under `lean -DwarningAsError=true lean/Core.lean`.
-/

namespace YM245Core

/-- Pure structural list helpers (avoiding Classical.choice from Init list/array fusion). -/
def allL {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allL p xs

def countL {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countL p xs

def sumMapL {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumMapL f xs

def filterL {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: filterL p xs else filterL p xs

def mapL {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: mapL f xs

def appendL {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: appendL xs ys

/-- Exact D4 root system (24 roots in Z^4). -/
def d4Roots : List (Int × Int × Int × Int) :=
  [ (1, 1, 0, 0), (1, -1, 0, 0), (-1, 1, 0, 0), (-1, -1, 0, 0),
    (1, 0, 1, 0), (1, 0, -1, 0), (-1, 0, 1, 0), (-1, 0, -1, 0),
    (1, 0, 0, 1), (1, 0, 0, -1), (-1, 0, 0, 1), (-1, 0, 0, -1),
    (0, 1, 1, 0), (0, 1, -1, 0), (0, -1, 1, 0), (0, -1, -1, 0),
    (0, 1, 0, 1), (0, 1, 0, -1), (0, -1, 0, 1), (0, -1, 0, -1),
    (0, 0, 1, 1), (0, 0, 1, -1), (0, 0, -1, 1), (0, 0, -1, -1) ]

def intEq (x y : Int) : Bool := match x - y with | Int.ofNat 0 => true | _ => false
def intLt (x y : Int) : Bool := match x - y with | Int.negSucc _ => true | Int.ofNat _ => false
def intLe (x y : Int) : Bool := match y - x with | Int.ofNat _ => true | Int.negSucc _ => false
def maxInt (x y : Int) : Int := if intLt x y then y else x
def minInt (x y : Int) : Int := if intLt x y then x else y

def isPosRootPure (r : Int × Int × Int × Int) : Bool :=
  let (a, b, c, d) := r
  if !intEq a 0 then intLt 0 a
  else if !intEq b 0 then intLt 0 b
  else if !intEq c 0 then intLt 0 c
  else intLt 0 d

def d4PosRootsPure : List (Int × Int × Int × Int) :=
  filterL isPosRootPure d4Roots

def isD4Root (r : Int × Int × Int × Int) : Bool :=
  let (a, b, c, d) := r
  (Nat.ble a.natAbs 1) && (Nat.ble b.natAbs 1) && (Nat.ble c.natAbs 1) && (Nat.ble d.natAbs 1) &&
  (Nat.beq ((a + b + c + d).natAbs % 2) 0) && intEq (a * a + b * b + c * c + d * d) 2

def add4 (u v : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)

def sub4 (u v : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2.1 - v.2.2.1, u.2.2.2 - v.2.2.2)

def dot4 (u v : Int × Int × Int × Int) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

def coordSpanOk (r1 r2 : Int × Int × Int × Int) : Bool :=
  let ok1 (a b : Int) := intLe (maxInt 0 (maxInt a b) - minInt 0 (minInt a b)) 1
  ok1 r1.1 r2.1 && ok1 r1.2.1 r2.2.1 && ok1 r1.2.2.1 r2.2.2.1 && ok1 r1.2.2.2 r2.2.2.2

def countTrisFor (r1 : Int × Int × Int × Int) : Nat :=
  countL (fun r2 => isD4Root (sub4 r2 r1)) d4Roots

def allIncidentTrisSpanLe1 : Bool :=
  allL (fun r1 => allL (fun r2 => if isD4Root (sub4 r2 r1) then coordSpanOk r1 r2 else true) d4Roots) d4Roots

def totalOrderedTris : Nat :=
  sumMapL countTrisFor d4Roots

def unorderedPosPairs : List ((Int × Int × Int × Int) × (Int × Int × Int × Int)) :=
  let rec go : List (Int × Int × Int × Int) → List ((Int × Int × Int × Int) × (Int × Int × Int × Int))
    | [] => []
    | r :: rs => appendL (mapL (fun s => (r, s)) rs) (go rs)
  go d4PosRootsPure

def countApexes (r s : Int × Int × Int × Int) : Nat :=
  countL (fun a => isD4Root (sub4 r a) && isD4Root (sub4 s a) && isD4Root (sub4 (add4 r s) a)) d4Roots

end YM245Core


