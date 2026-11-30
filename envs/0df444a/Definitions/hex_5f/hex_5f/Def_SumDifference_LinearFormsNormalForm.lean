-- Prove2me | Definitions.hex_5f.hex_5f.Def_SumDifference_LinearFormsNormalForm
-- name    : SumDifference_LinearFormsNormalForm
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:46:25.028122+00:00
-- url     : https://prove2.me/theorems/5f5f4db1-74b5-4a8f-a987-a6f6255b223d
-- title:
--   Linear Forms Normal Form
-- statement:
--   Definitions and structural lemmas for Linear Forms Normal Form, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsNormalForm.lean

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace SumsDifferences
namespace CoupledForms
def vsubq (v w : V4) (q : ℤ) : V4 :=
  (v.1 - q * w.1, v.2.1 - q * w.2.1, v.2.2.1 - q * w.2.2.1, v.2.2.2 - q * w.2.2.2)
def col (k : ℕ) (v : V4) : ℤ :=
  match k with
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | _ => v.2.2.2
def lcI : List ℤ → List V4 → V4
  | a :: m, c :: l =>
    let r := lcI m l
    (a * c.1 + r.1, a * c.2.1 + r.2.1, a * c.2.2.1 + r.2.2.1, a * c.2.2.2 + r.2.2.2)
  | _, _ => (0, 0, 0, 0)
abbrev SRow := V4 × List ℤ
def euclid (k : ℕ) : ℕ → List SRow → Option SRow × List SRow
  | 0, rs => (none, rs.filter fun r => col k r.1 == 0)
  | fuel + 1, rs =>
    let nz := rs.filter fun r => col k r.1 != 0
    let z := rs.filter fun r => col k r.1 == 0
    match nz with
    | [] => (none, z)
    | [p] => (some p, z)
    | r0 :: rest =>
      let p := rest.foldl (fun a b => if (col k b.1).natAbs < (col k a.1).natAbs then b else a) r0
      let others := (nz.erase p).map fun r =>
        let q := col k r.1 / col k p.1
        (vsubq r.1 p.1 q, List.zipWith (fun x y => x - q * y) r.2 p.2)
      euclid k fuel (p :: others ++ z)
def echelon : List ℕ → List SRow → List (ℕ × SRow)
  | [], _ => []
  | k :: ks, rs =>
    match euclid k 40 rs with
    | (none, rest) => echelon ks rest
    | (some p, rest) => (k, p) :: echelon ks rest
def reduceT : List (ℕ × SRow) → V4 × List ℤ → Option (List ℤ)
  | [], (g, c) => if g = (0, 0, 0, 0) then some c else none
  | (k, p) :: bs, (g, c) =>
    let d := col k p.1
    if col k g % d = 0 then
      let q := col k g / d
      reduceT bs (vsubq g p.1 q, List.zipWith (fun x y => x + q * y) c p.2)
    else none
def initRows (l : List V4) : List SRow :=
  let n := l.length
  (List.range n).zip l |>.map fun (i, v) => (v, (List.range n).map fun j => if j = i then 1 else 0)
def solve (l : List V4) (g : V4) : Option (List ℤ) :=
  reduceT (echelon [0, 1, 2, 3] (initRows l)) (g, List.replicate l.length 0)
structure Prep where
  n : ℕ
  m1 : Option (List ℤ)
  m2 : Option (List ℤ)
  basis : List (ℕ × SRow)
  len : ℕ
def prep (l : List V4) : Prep :=
  let m1 := solve l (1, -1, 0, 0)
  let m2 := solve l (0, 0, 1, -1)
  let e1 : List V4 := if m1.isSome then [(1, 0, 0, 0), (0, 1, 0, 0)] else []
  let e2 : List V4 := if m2.isSome then [(0, 0, 1, 0), (0, 0, 0, 1)] else []
  let l' := l ++ e1 ++ e2
  ⟨l.length, m1, m2, echelon [0, 1, 2, 3] (initRows l'), l'.length⟩
def detWitP (P : Prep) (f : V4) : Option (List ℤ × List ℤ × List ℤ × V4) :=
  match reduceT P.basis (f, List.replicate P.len 0) with
  | none => none
  | some k =>
    let r := k.drop P.n
    let ab : ℤ × ℤ := if P.m1.isSome then (r.getD 0 0, r.getD 1 0) else (0, 0)
    let r' := if P.m1.isSome then r.drop 2 else r
    let ce : ℤ × ℤ := if P.m2.isSome then (r'.getD 0 0, r'.getD 1 0) else (0, 0)
    some (k.take P.n, P.m1.getD [], P.m2.getD [], (ab.1, ab.2, ce.1, ce.2))
def verifyWit (l : List V4) (f : V4) (w : List ℤ × List ℤ × List ℤ × V4) : Bool :=
  let e := w.2.2.2
  let s := lcI w.1 l
  decide (f = (s.1 + e.1, s.2.1 + e.2.1, s.2.2.1 + e.2.2.1, s.2.2.2 + e.2.2.2)) &&
  (decide (e.1 = 0 ∧ e.2.1 = 0) || decide (lcI w.2.1 l = (1, -1, 0, 0))) &&
  (decide (e.2.2.1 = 0 ∧ e.2.2.2 = 0) || decide (lcI w.2.2.1 l = (0, 0, 1, -1)))
def detCheckP (l : List V4) (P : Prep) (f : V4) : Bool :=
  match detWitP P f with
  | some w => verifyWit l f w
  | none => false
def detAll (l l' : List V4) : Bool :=
  l'.all (detCheckP l (prep l))
def detEq (l₁ l₂ : List V4) : Bool :=
  detAll l₁ l₂ && detAll l₂ l₁
def hlEq (l₁ l₂ : List V4) : Bool :=
  detEq l₁ l₂ || detEq l₁ (l₂.map sw4)
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
end CoupledForms
end SumsDifferences


