-- Prove2me | Definitions.hex_1d.hex_e0.Def_MinModulusFiniteCubeCertificate
-- name    : MinModulusFiniteCubeCertificate
-- status  : Definition
-- author  : @jarfo
-- created : 2026-10-16T11:07:07.669444+00:00
-- url     : https://prove2.me/theorems/1de07e82-b02c-40d9-9c47-d8895819b57b
-- title:
--   Finite normalized cube obstruction checker
-- statement:
--   A computational interface for necessary conditions on normalized minimum-rigid five-tuples. It constructs subset sums modulo q, their bit masks, doubled-target counts, and short-relation tests. The certificate cert(q,b) exhaustively rejects increasing tuples [1,b,c,d,e] satisfying these necessary conditions. Soundness and finite evaluations are separate theorems.

import Mathlib

namespace MinimumCubeFinite
def cubeNat (q : ℕ) : List ℕ → List ℕ
  | [] => [0]
  | a :: l => let c := cubeNat q l; c ++ c.map (fun b => (a+b)%q)

def targets (q : ℕ) (l : List ℕ) : ℕ :=
  (l.filter (fun b => l.any (fun a => (2*a)%q == b))).length

def mask (l : List ℕ) : ℕ := l.foldr (fun a b => (2^a) ||| b) 0

def topGood (q : ℕ) (l : List ℕ) : Bool :=
  let c := cubeNat q l
  ((c.map (fun a => 2^a)).sum == mask c) && l.all (fun a =>
    !(c.contains ((2*a)%q)) || (2*a)%q == 0 || l.contains ((2*a)%q))

def no23 (q : ℕ) (l : List ℕ) : Bool :=
  l.all (fun a => l.all (fun b => (2*a+3*b)%q != l.sum%q))

def cert (q b : ℕ) : Bool :=
  !(1<b && targets q [1,b]<2 && topGood q [1,b]) || (List.range q).all fun c =>
  !(b<c && targets q [1,b,c]<2 && topGood q [1,b,c]) || (List.range q).all fun d =>
  !(c<d && targets q [1,b,c,d]<2 && topGood q [1,b,c,d]) || (List.range q).all fun e =>
  !(d<e && targets q [1,b,c,d,e]<2 &&
    (q != 40 || ([1,b,c,d,e].filter (fun x => x%2==1)).length==3) &&
    topGood q [1,b,c,d,e] && no23 q [1,b,c,d,e])

end MinimumCubeFinite


