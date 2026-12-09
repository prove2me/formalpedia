-- Prove2me | Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
-- name    : ManyPts_Hyper
-- status  : Definition
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:31:10.131985+00:00
-- url     : https://prove2.me/theorems/0ffbb8ef-8ff1-593a-8bfa-1bc29cfd7509
-- title:
--   Finite-field point enumeration and a Bezout smoothness check for hyperelliptic models
-- statement:
--   Over a prime field F_p this module defines Horner evaluation of a polynomial, the number of square roots of a field element, the affine point enumeration of y^2=f(x), the points-at-infinity rule, the total enumeration `npoints`, polynomial addition, multiplication and formal derivative over F_p, and `bezoutOK f u v p`, which tests the polynomial identity u*f + v*f' = 1 that certifies f squarefree (equivalently, smoothness of the affine model).
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
set_option maxRecDepth 1000000
namespace ManyPts

def evalp (c : List Nat) (x p : Nat) : Nat :=
  c.foldr (fun ci acc => (acc * x + ci) % p) 0

-- number of y in F_p with y^2 = a
def rootcount2 (a p : Nat) : Nat :=
  (List.range p).foldl (fun acc y => if (y * y) % p == a % p then acc + 1 else acc) 0

def affineCount (c : List Nat) (p : Nat) : Nat :=
  (List.range p).foldl (fun acc x => acc + rootcount2 (evalp c x p) p) 0

def isNonzeroSquare (a p : Nat) : Bool :=
  a % p != 0 && (List.range p).any (fun y => (y * y) % p == a % p)

-- total smooth-projective F_p-point count of y^2 = f(x)
def npoints (c : List Nat) (p : Nat) : Nat :=
  let d := c.length - 1
  let lead := c.reverse.headD 0
  let inf := if d % 2 == 1 then 1 else (if isNonzeroSquare lead p then 2 else 0)
  affineCount c p + inf

-- ---- in-kernel smoothness via an explicit Bezout certificate ----
-- The affine model y^2=f is smooth iff f is squarefree iff gcd(f,f')=1, i.e. there
-- exist polynomials u,v with u*f + v*f' = 1 over F_p. We VERIFY such a witness
-- (cofactors computed externally) by a kernel-checked polynomial identity; combined
-- with the standard hyperelliptic genus formula (deg f-1)/2 (cited), this pins the genus.

def padd (a b : List Nat) (p : Nat) : List Nat :=
  (List.range (max a.length b.length)).map (fun i => ((a.getD i 0) + (b.getD i 0)) % p)
def pmul (a b : List Nat) (p : Nat) : List Nat :=
  if a.isEmpty || b.isEmpty then [] else
  (List.range (a.length + b.length - 1)).map (fun k =>
    ((List.range (k + 1)).foldl (fun s i => (s + (a.getD i 0) * (b.getD (k - i) 0)) % p) 0))
def pderiv (c : List Nat) (p : Nat) : List Nat :=
  (List.range c.length).filterMap (fun i => if i ≥ 1 then some (c.getD i 0 * i % p) else none)
-- trim trailing zeros for identity comparison with [1]
def ptrim (c : List Nat) : List Nat := (c.reverse.dropWhile (· == 0)).reverse
-- u*f + v*f' = 1  (smoothness witness)
def bezoutOK (f u v : List Nat) (p : Nat) : Bool :=
  ptrim (padd (pmul u f p) (pmul v (pderiv f p) p) p) == [1]

end ManyPts


