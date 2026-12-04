-- Prove2me | Definitions.hex_82.hex_8c.Def_VHC_DodControl
-- name    : VHC_DodControl
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-04T04:37:32.982486+00:00
-- url     : https://prove2.me/theorems/828c2c4a-a3b0-5f08-8066-cd4227fc7683
-- title:
--   Dodgson control elections for quantified DNF
-- statement:
--   Two explicit elections encode a quantified DNF formula, one for candidate addition and one for unrestricted candidate deletion. A ballot paired with its reverse specifies an upward move. McGarvey pairs set the majority tallies.
-- source:
--   Very hard electoral control problems, Dodgson hardness construction.

import Definitions.hex_c4.hex_3d.Def_VHC_KemCCAC

/-! Dodgson candidate control elections for quantified DNF. The ordinary
names, buffer banks, preferred candidate, rival and referees have disjoint tags.
Each programmable ballot is paired with its reverse. The additional
McGarvey pairs fix the pairwise tallies. -/
namespace VHC.DodControl
open BudgetCoreExchange
abbrev Names := List ℕ
abbrev Votes := List Names
abbrev RawLit := ℕ × ℕ × ℕ
abbrev Term := List RawLit
abbrev Terms := List Term
abbrev Formula := ℕ × ℕ × Terms
/-- Raw fields are the variable kind, the variable index, and the sign. -/
def literal {n m : ℕ} (l : Lit n m) : RawLit := match l.1 with
  | .inl i => (0,i.val,l.2.toNat)
  | .inr j => (1,j.val,l.2.toNat)
def forget (φ : DNF) : Formula := (φ.n,φ.m,φ.terms.map (List.map literal))
abbrev I := ℕ × ℕ
def name (tag i j : ℕ) := Nat.pair tag (Nat.pair i j)
def p := name 0 0 0
def q := name 1 0 0
def blocker (v b : ℕ) := name 2 v b
def gate (v j : ℕ) := name 3 v j
def clause (i : ℕ) := name 4 i 0
def token (o : I) := name 5 o.1 o.2
def marker (v : ℕ) := name 6 v 0
def pFill (i : ℕ) := name 7 i 0
def qFill (i : ℕ) := name 8 i 0
def referee (i : ℕ) := name 9 i 0
def guard (bank i : ℕ) := name 10 bank i

def occs (x : Formula) : List I :=
  (List.range x.2.2.length).flatMap (fun i => (List.range (x.2.2.getD i []).length).map (fun j => (i,j)))
def raw (x : Formula) (o : I) : RawLit := (x.2.2.getD o.1 []).getD o.2 (0,0,0)
def yOcc (x : Formula) := (occs x).filter (fun o => decide ((raw x o).1=1))
def copies (x : Formula) := 3*x.1+1
def blockers (x : Formula) := (List.range x.1).flatMap (fun i => [blocker i 0,blocker i 1])
def gates (x : Formula) := (List.range x.1).flatMap (fun i => (List.range (copies x)).map (gate i))
def refs (x : Formula) := (List.range (x.1+1)).map referee
def coreQ (x : Formula) := (List.range x.2.2.length).map clause ++ (yOcc x).map token ++ (List.range x.2.1).map marker
def fillsP (x : Formula) := (List.range ((coreQ x).length+(refs x).length+2)).map pFill
def fillsQ (x : Formula) := (List.range ((gates x).length+1)).map qFill
def targetsP (x : Formula) := gates x ++ fillsP x
def targetsQ (x : Formula) := coreQ x ++ fillsQ x
/-- The preferred candidate must also pass the rival once. The rival must pass the preferred candidate and each referee once. -/
def bound (x : Formula) := (targetsP x).length+1
def bank (x : Formula) (j : ℕ) := (List.range (bound x+x.1+4)).map (guard j)
def ordinary (x : Formula) := blockers x ++ targetsP x ++ targetsQ x ++ ((List.range 4).flatMap (bank x))
def base (x : Formula) := bank x 0 ++ [p] ++ bank x 1 ++ [q] ++ bank x 2 ++
  refs x ++ blockers x ++ targetsP x ++ targetsQ x ++ bank x 3
def occurrenceMenu (x : Formula) (o : I) : Names :=
  let l := raw x o
  [if l.1=0 then blocker l.2.1 l.2.2 else token o,clause o.1]
def variableMenu (x : Formula) (v b : ℕ) :=
  ((yOcc x).filter (fun o => decide (raw x o=(1,v,b)))).map token ++ [marker v]
def menusP (x : Formula) : List Names :=
  (List.range x.1).flatMap (fun i => (List.range (copies x)).flatMap (fun j =>
    [[blocker i 0,gate i j],[blocker i 1,gate i j]])) ++ (fillsP x).map (fun c => [c])
def menusQ (x : Formula) : List Names :=
  (occs x).map (occurrenceMenu x) ++ (List.range x.2.1).flatMap (fun v =>
    [variableMenu x v 0,variableMenu x v 1]) ++ (fillsQ x).map (fun c => [c])
def ballot (names : Names) (preferred : ℕ) (upward : Names) : Names :=
  upward.reverse ++ [preferred] ++ names.filter (fun a => a≠preferred ∧ a∉upward)
def rows (x : Formula) : Votes :=
  (menusP x).map (ballot (base x) p) ++ (menusQ x).map (ballot (base x) q) ++
    [ballot (base x) q [p]] ++ (refs x).map (fun d => ballot (base x) q [d])
def edges (x : Formula) : List (ℕ × ℕ) :=
  let o := ordinary x
  let ds := refs x
  ((o.filter (fun a => a∉targetsP x)).map (fun a => (p,a))) ++
  ((o.filter (fun a => a∉targetsQ x)).map (fun a => (q,a))) ++
  ds.flatMap (fun d => List.replicate (bound x-2) (p,d)) ++
  ds.flatMap (fun d => o.flatMap (fun a => List.replicate (bound x) (d,a))) ++
  (ds.product ds).filter (fun e => decide (e.1 < e.2))
def votes (x : Formula) := (rows x).flatMap (fun v => [v,v.reverse]) ++ Kem.mcVotes (base x) (edges x)
def addition (x : Formula) := ((base x).filter (fun a => a∉blockers x),blockers x,votes x,2*x.1,p)
def deletion (x : Formula) := (base x,votes x,x.1,p)

def addInstance (φ : DNF) := addition (forget φ)
def deleteInstance (φ : DNF) := deletion (forget φ)
end VHC.DodControl


