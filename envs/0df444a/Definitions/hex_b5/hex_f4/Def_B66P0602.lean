-- Prove2me | Definitions.hex_b5.hex_f4.Def_B66P0602
-- name    : B66P0602
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:19:01.739937+00:00
-- url     : https://prove2.me/theorems/b5f42bd2-1d5c-520e-9bb4-c517641e62a0
-- title:
--   Arithmetic registers, Boolean prefix branches, and a shared gate budget
-- statement:
--   The arithmetic circuit is a list of scalar, input, add, subtract, and multiply gates with references to earlier registers. The Boolean division recursion returns a multilinear interpolation of the Boolean leaves and correction coefficients for the selected variables.
-- source:
--   Formalized research result, inventory entry P06-02.

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Logic.Function.Basic

namespace SharedBooleanDivision

inductive Gate (R J : Type*) where
  | scalar (x : R)
  | variable (i : J)
  | add (a b : ℕ)
  | sub (a b : ℕ)
  | mul (a b : ℕ)

/-- An arithmetic circuit in reverse register indexing: 0 reads the latest
    available gate, 1 the previous gate, and so on. Unavailable reads get 0.
    Each gate is computed once and its register can be reused arbitrarily. -/
def run {A R J : Type*} [Zero A] (eval : (ℕ → A) → Gate R J → A)
    (gates : List (Gate R J)) (regs : List A := []) : A :=
  match gates with
  | [] => regs.headD 0
  | g::gs => run eval gs (eval (fun i => regs[i]?.getD 0) g :: regs)

def ordinary {R J : Type*} [CommRing R] (ρ : J → R) (gates : List (Gate R J)) : R :=
  run (fun regs g => match g with
    | .scalar x => x
    | .variable i => ρ i
    | .add a b => regs a + regs b
    | .sub a b => regs a - regs b
    | .mul a b => regs a * regs b) gates

def generator {R : Type*} [CommRing R] (x : R) : R := x*x-x
def branch {R : Type*} [CommRing R] (x a b : R) : R := (1-x)*a+x*b

structure Registers (R : Type*) where
  orig : R
  lo : R
  hi : R
  quot : R

instance {R : Type*} [Zero R] : Zero (Registers R) := ⟨⟨0,0,0,0⟩⟩

def step {R J : Type*} [CommRing R] [DecidableEq J] (ρ : J → R) (v : J)
    (regs : ℕ → Registers R) (g : Gate R J) : Registers R :=
  match g with
  | .scalar r => ⟨r,r,r,0⟩
  | .variable i => if i=v then ⟨ρ i,0,1,0⟩ else ⟨ρ i,ρ i,ρ i,0⟩
  | .add a b =>
    let f := regs a; let g := regs b
    ⟨f.orig+g.orig,f.lo+g.lo,f.hi+g.hi,f.quot+g.quot⟩
  | .sub a b =>
    let f := regs a; let g := regs b
    ⟨f.orig-g.orig,f.lo-g.lo,f.hi-g.hi,f.quot-g.quot⟩
  | .mul a b =>
    let f := regs a; let g := regs b
    ⟨f.orig*g.orig,f.lo*g.lo,f.hi*g.hi,
      (f.hi-f.lo)*(g.hi-g.lo)+f.quot*g.orig+branch (ρ v) f.lo f.hi*g.quot⟩

def convert {R J : Type*} [CommRing R] [DecidableEq J] (ρ : J → R) (v : J)
    (gates : List (Gate R J)) : Registers R := run (step ρ v) gates

/-- The original circuit is converted only on the Boolean prefix branches,
    never by iterating the conversion on syntactically expanded residuals.
    Each internal node stores its local quotient and interpolates the later
    coefficients and final remainder from its two children. -/
def normalize {R J : Type*} [CommRing R] [DecidableEq J] (gates : List (Gate R J)) :
    List J → (J → R) → R × (J → R)
  | [], ρ => (ordinary ρ gates,fun _ => 0)
  | v::vs, ρ =>
    let l := normalize gates vs (Function.update ρ v 0)
    let h := normalize gates vs (Function.update ρ v 1)
    (branch (ρ v) l.1 h.1, fun j => if j=v then (convert ρ v gates).quot
      else branch (ρ v) (l.2 j) (h.2 j))

/-- Conservative operation count of the displayed shared DAG. A leaf evaluates
    the original gates. An internal node needs at most 14 operations per
    original gate (including the 3 original/endpoint multiplications, the
    displayed branch and quotient), and at most 4 for each combined output.
    The low/high child registers and common gate values are reused, not copied. -/
def cost (s : ℕ) : ℕ → ℕ
  | 0 => s+1
  | h+1 => 2*cost s h + 14*(s+1) + 4*(h+1)

def certificate {R J : Type*} [CommRing R] (ρ Q : J → R) : List J → R
  | [] => 0
  | j::js => generator (ρ j)*Q j + certificate ρ Q js

end SharedBooleanDivision


