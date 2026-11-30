-- Prove2me | Definitions.hex_1a.hex_c7.Def_B66P0616
-- name    : B66P0616
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:23:43.718308+00:00
-- url     : https://prove2.me/theorems/1ac74589-5864-57ec-9607-6d404bea4bf0
-- title:
--   Binary coefficient columns, frames and local inclusion tests for separated products
-- statement:
--   A frame consists of a pivot slot and a lower frame. Its represented vectors are binary linear combinations of its displayed columns. Coefficient transitions are coordinatewise multiplication, with final parity as the output functional.
-- source:
--   Formalized research result, inventory entry P06-16.

import Std

namespace BinaryCoefficientSpace

/-- A binary column of height k, with its first coordinate outermost. -/
def V : Nat → Type | 0 => Unit | k+1 => Bool × V k

def zero : (k : Nat) → V k | 0 => () | k+1 => (false, zero k)
def plus : (k : Nat) → V k → V k → V k
  | 0, _, _ => () | k+1, (a,x), (b,y) => (a ^^ b, plus k x y)
def diag : (k : Nat) → V k → V k → V k
  | 0, _, _ => () | k+1, (a,x), (b,y) => (a && b, diag k x y)
def parity : (k : Nat) → V k → Bool
  | 0, _ => false | k+1, (a,x) => a ^^ parity k x

/-- A padded binary echelon frame: one optional pivot (zero encodes no pivot)
and a frame on the remaining rows. There are exactly k column slots. -/
def Frame : Nat → Type | 0 => Unit | k+1 => V (k+1) × Frame k

def columns : (k : Nat) → Frame k → List (V k)
  | 0, _ => []
  | k+1, (p,f) => p :: (columns k f).map (fun x => (false,x))

def combine (k : Nat) (b : List (V k)) : List Bool → V k
  | cs => ((b.zip cs).foldr (fun (v,t) r => if t then plus k v r else r) (zero k))

def inside (k : Nat) (f : Frame k) (v : V k) : Prop :=
  ∃ cs, cs.length = k ∧ combine k (columns k f) cs = v

/-- The e-th vector in a layer gives the e-th coefficient in each of the k
univariate factors. Choosing one exponent per layer gives a single coefficient
of the sum of separated products, by taking parity after all diagonal maps. -/
def vanish (k : Nat) : List (List (V k)) → V k → Prop
  | [], x => parity k x = false
  | ds :: tail, x => ∀ d ∈ ds, vanish k tail (diag k d x)

/-- Local certificate checks only the columns, not every vector in the span. -/
def tailCertificate (k : Nat) : Frame k → List (List (V k)) → Prop
  | f, [] => ∀ v ∈ columns k f, parity k v = false
  | f, ds :: tail => ∃ g : Frame k,
      (∀ d ∈ ds, ∀ v ∈ columns k f, inside k g (diag k d v)) ∧ tailCertificate k g tail

def certified (k : Nat) (ds : List (List (V k))) (initial : V k) : Prop :=
  ∃ f : Frame k, inside k f initial ∧ tailCertificate k f ds

end BinaryCoefficientSpace


