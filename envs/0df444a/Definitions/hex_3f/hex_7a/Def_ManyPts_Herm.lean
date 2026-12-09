-- Prove2me | Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
-- name    : ManyPts_Herm
-- status  : Definition
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:31:10.643492+00:00
-- url     : https://prove2.me/theorems/3f7aee40-e8a2-5f7e-b3b7-dfc48757d69b
-- title:
--   Projective point enumeration over F_{p^2} for Hermitian curves
-- statement:
--   This module models F_{p^2} as F_p[t]/(t^2+a t+b), with field addition, multiplication, powering and a square-root count, and defines the enumeration of the nonzero points of the cone X^n+Y^n+Z^n=0 together with the projective point count obtained by dividing by |F_{p^2}^*|.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
set_option maxRecDepth 1000000
namespace ManyPts

abbrev FF := Nat × Nat   -- (c0, c1)  ==  c0 + c1 * t

def addF (p : Nat) (x y : FF) : FF := ((x.1 + y.1) % p, (x.2 + y.2) % p)

/-- Multiply in F_p[t]/(t^2 + a t + b), using t^2 = -(a t + b). -/
def mulF (p a b : Nat) (x y : FF) : FF :=
  let nb := (p - b % p) % p   -- -b mod p
  let na := (p - a % p) % p   -- -a mod p
  ( (x.1 * y.1 + x.2 * y.2 * nb) % p,
    (x.1 * y.2 + x.2 * y.1 + x.2 * y.2 * na) % p )

def powF (p a b : Nat) (x : FF) : Nat → FF
  | 0     => (1 % p, 0)
  | n + 1 => mulF p a b (powF p a b x n) x

def isZ (x : FF) : Bool := (x.1 == 0) && (x.2 == 0)

def elems (p : Nat) : List FF :=
  (List.range p).flatMap (fun c0 => (List.range p).map (fun c1 => (c0, c1)))

/-- Nonzero points of the cone X^n+Y^n+Z^n=0 in (F_{p^2})^3.
    n-th powers are precomputed once per field element for kernel efficiency. -/
def coneNonzero (p a b n : Nat) : Nat :=
  let ps := (elems p).map (fun x => (powF p a b x n, isZ x))
  ps.foldl (fun acc x =>
    ps.foldl (fun acc y =>
      ps.foldl (fun acc z =>
        if isZ (addF p (addF p x.1 y.1) z.1) && !(x.2 && y.2 && z.2)
        then acc + 1 else acc) acc) acc) 0

/-- Projective point count = cone-nonzero / |F_{p^2}^*| = cone-nonzero / (p^2 - 1). -/
def projPoints (p a b n : Nat) : Nat := coneNonzero p a b n / (p * p - 1)

end ManyPts


