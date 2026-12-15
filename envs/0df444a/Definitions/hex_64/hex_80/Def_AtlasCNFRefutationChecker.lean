-- Prove2me | Definitions.hex_64.hex_80.Def_AtlasCNFRefutationChecker
-- name    : AtlasCNFRefutationChecker
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:05:58.057698+00:00
-- url     : https://prove2.me/theorems/648069d6-5c45-5cf9-9e6c-9abd6d6d871b
-- title:
--   Atlas CNF refutation checker with blocked-clause addition
-- statement:
--   Boolean checker for a list of added CNF clauses. A step is weakening, resolution with optional weakening, or blocked-clause addition on a pivot. The raw checker parses the canonical Atlas pair of formula and trace, validates all lengths, re-encodes the pair to enforce canonical syntax, and replays the additions until the final database contains an empty clause.
-- source:
--   Supporting construction for the positive direction of Atlas TCS-0002, https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/More.lean. For the resolution and blocked-clause proof-system background see https://doi.org/10.4230/LIPIcs.ITCS.2023.101.

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

namespace AtlasCNFRefutation
open AtlasA

abbrev Lit := Bool × Nat
abbrev Clause := List Lit

def opposite (p : Lit) : Lit := (!p.1, p.2)

def weakening (G : CNF3) (C : Clause) : Bool :=
  G.any fun A => A.all fun a => C.contains a

def resolution (G : CNF3) (C : Clause) : Bool :=
  G.any fun A => A.any fun p => G.any fun B =>
    B.contains (opposite p) &&
    (A.all fun a => a == p || C.contains a) &&
    (B.all fun b => b == opposite p || C.contains b)

/-- A blocked-clause test. Each old clause containing the opposite pivot must
contain the opposite of some other literal of the new clause. The witness
uses a variable different from the pivot. Fresh variables may be introduced. -/
def blocked (G : CNF3) (C : Clause) : Bool :=
  C.any fun p => G.all fun B => !(B.contains (opposite p)) ||
    C.any fun a => (a.2 != p.2) && B.contains (opposite a)

def legal (G : CNF3) (C : Clause) : Bool :=
  weakening G C || resolution G C || blocked G C

def replay (G : CNF3) : CNF3 → Bool
  | [] => G.contains []
  | C :: rest => legal G C && replay (C :: G) rest

/-- Read the unary bit-length header and its payload. -/
def readPack (xs : Bits) : Option (Bits × Bits) :=
  let n := (xs.takeWhile id).length
  match xs.drop n with
  | false :: rest => if n ≤ rest.length then some (rest.take n,rest.drop n) else none
  | _ => none

def little : Bits → Nat
  | [] => 0
  | b :: bs => Nat.bit b (little bs)

def readNat (xs : Bits) : Option (Nat × Bits) := do
  let (digits,rest) ← readPack xs
  return (little digits.reverse,rest)

def readMany {α : Type} (one : Bits → Option (α × Bits)) : Nat → Bits → Option (List α × Bits)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (a,ys) ← one xs
    let (as,zs) ← readMany one n ys
    return (a :: as,zs)

def literal : Bits → Option (Lit × Bits)
  | [] => none
  | b :: xs => do
    let (n,ys) ← readNat xs
    return ((b,n),ys)

/-- Each item consumes at least one bit. Reject oversized counts before traversing them. -/
def counted {α : Type} (one : Bits → Option (α × Bits)) (xs : Bits) :
    Option (List α × Bits) := do
  let (n,ys) ← readNat xs
  if n ≤ ys.length then readMany one n ys else none

def parseCNF := counted (counted literal)

def acceptBytes (x : Bits) : Bool := Id.run do
  let some (f,p) := readPack x | return false
  let some (F,[]) := parseCNF f | return false
  let some (T,[]) := parseCNF p | return false
  return x == AtlasA.pair (cnfBytes F) (cnfBytes T) && replay F T

/-- The verifier language on the exact canonical Atlas encodings of both the
input formula and the list of added clauses. Acceptance requires the empty
clause in the final database. -/
def verifier : Lang := fun x =>
  ∃ F T : CNF3, x = pair (cnfBytes F) (cnfBytes T) ∧ replay F T = true

end AtlasCNFRefutation

def AtlasCNFRefutationChecker := AtlasCNFRefutation.verifier


