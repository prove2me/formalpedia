-- Prove2me | Definitions.hex_37.hex_23.Def_CommutativeRankNC_Approximation_UC
-- name    : CommutativeRankNC_Approximation_UC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:07:11.301058+00:00
-- url     : https://prove2.me/theorems/3723630b-35ba-5b16-b0a9-d76444fec00f
-- title:
--   Uniform circuit description languages (counter machines, array programs)
-- statement:
--   Two small description languages used to build logspace-uniform Boolean circuit families.
--
--   1. **Counter machines** `Cmd`: programs over natural-number registers with increment, decrement, zero test, bounded loops and bit emission. The bounded semantics $\mathrm{ExecB}_W$ only allows register values below $2^W$; register $0$ initially holds the input length $N$.
--   2. **Array programs** `Prog`: a list of array declarations, each with dimension expressions and one gate body per element (constant, negation, conjunction, disjunction, or a branch on an arithmetic comparison of the element's indices). References address input bits or earlier array elements by index expressions $E$ (arithmetic in $N$ and the indices, with powers of two and bounded iteration). `circuitOf P N` is the Boolean circuit family obtained by laying out all arrays in order, one gate per element.
--
--   `BoundedBy P N B` bounds the number of gates and all values of index expressions by $B$; it is the hypothesis under which the family is shown to be logspace uniform.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_ba.hex_64.Def_CommutativeRankNC_Approximation_BooleanNC
namespace CommutativeRankNC.Approximation
namespace UC
inductive Cmd where
  | skip : Cmd
  | inc : ℕ → Cmd
  | dec : ℕ → Cmd
  | emit : Bool → Cmd
  | seq : Cmd → Cmd → Cmd
  | ifz : ℕ → Cmd → Cmd → Cmd
  | loop : ℕ → Cmd → Cmd
structure CState where
  regs : ℕ → ℕ
  out : List Bool
inductive ExecB (W : ℕ) : Cmd → CState → CState → Prop where
  | skip (s : CState) : ExecB W .skip s s
  | inc (r : ℕ) (s : CState) (h : s.regs r + 1 < 2 ^ W) :
      ExecB W (.inc r) s ⟨Function.update s.regs r (s.regs r + 1), s.out⟩
  | dec (r : ℕ) (s : CState) :
      ExecB W (.dec r) s ⟨Function.update s.regs r (s.regs r - 1), s.out⟩
  | emit (b : Bool) (s : CState) : ExecB W (.emit b) s ⟨s.regs, s.out ++ [b]⟩
  | seq (c₁ c₂ : Cmd) (s s₁ s₂ : CState) :
      ExecB W c₁ s s₁ → ExecB W c₂ s₁ s₂ → ExecB W (.seq c₁ c₂) s s₂
  | ifzZero (r : ℕ) (c₁ c₂ : Cmd) (s s' : CState) :
      s.regs r = 0 → ExecB W c₁ s s' → ExecB W (.ifz r c₁ c₂) s s'
  | ifzPos (r : ℕ) (c₁ c₂ : Cmd) (s s' : CState) :
      s.regs r ≠ 0 → ExecB W c₂ s s' → ExecB W (.ifz r c₁ c₂) s s'
  | loopDone (r : ℕ) (c : Cmd) (s : CState) :
      s.regs r = 0 → ExecB W (.loop r c) s s
  | loopStep (r : ℕ) (c : Cmd) (s s₁ s₂ : CState) :
      s.regs r ≠ 0 → ExecB W c s s₁ → ExecB W (.loop r c) s₁ s₂ → ExecB W (.loop r c) s s₂
def initState (N : ℕ) : CState := ⟨fun r => if r = 0 then N else 0, []⟩
inductive E where
  | N : E
  | v : ℕ → E
  | c : ℕ → E
  | add : E → E → E
  | sub : E → E → E
  | mul : E → E → E
  | div : E → E → E
  | mod : E → E → E
  | pow2 : E → E
  | lt : E → E → E → E → E
  | iter : E → E → E → E
def E.eval (N : ℕ) (σ : List ℕ) : E → ℕ
  | .N => N
  | .v i => σ.getD i 0
  | .c k => k
  | .add a b => a.eval N σ + b.eval N σ
  | .sub a b => a.eval N σ - b.eval N σ
  | .mul a b => a.eval N σ * b.eval N σ
  | .div a b => a.eval N σ / b.eval N σ
  | .mod a b => a.eval N σ % b.eval N σ
  | .pow2 a => 2 ^ a.eval N σ
  | .lt a b x y => if a.eval N σ < b.eval N σ then x.eval N σ else y.eval N σ
  | .iter n f x₀ =>
    (Nat.iterate (fun p : ℕ × ℕ => (f.eval N (p.1 :: p.2 :: σ), p.2 + 1)) (n.eval N σ)
      (x₀.eval N σ, 0)).1
def E.maxv (N : ℕ) (σ : List ℕ) : E → ℕ
  | .N => N
  | .v i => σ.getD i 0
  | .c k => k
  | .add a b => max (a.eval N σ + b.eval N σ) (max (a.maxv N σ) (b.maxv N σ))
  | .sub a b => max (a.maxv N σ) (b.maxv N σ)
  | .mul a b => max (a.eval N σ * b.eval N σ) (max (a.maxv N σ) (b.maxv N σ))
  | .div a b => max (a.maxv N σ) (b.maxv N σ)
  | .mod a b => max (a.maxv N σ) (b.maxv N σ)
  | .pow2 a => max (2 ^ a.eval N σ) (a.maxv N σ)
  | .lt a b x y => max (max (a.maxv N σ) (b.maxv N σ)) (max (x.maxv N σ) (y.maxv N σ))
  | .iter n f x₀ =>
    max (max (n.maxv N σ) (x₀.maxv N σ))
      ((List.range (n.eval N σ)).foldl (fun mx j =>
        max mx (f.maxv N ((Nat.iterate (fun p : ℕ × ℕ => (f.eval N (p.1 :: p.2 :: σ), p.2 + 1)) j
          (x₀.eval N σ, 0)).1 :: j :: σ))) 0)
inductive Ref where
  | inp : E → Ref
  | arr : ℕ → List E → Ref
inductive Body where
  | const : Bool → Body
  | not : Ref → Body
  | and : Ref → Ref → Body
  | or : Ref → Ref → Body
  | ite : E → E → Body → Body → Body
structure Decl where
  dims : List E
  body : Body
structure Prog where
  decls : List Decl
  out : ℕ
def Decl.dimsN (d : Decl) (N : ℕ) : List ℕ := d.dims.map (E.eval N [])
def Decl.sizeN (d : Decl) (N : ℕ) : ℕ := (d.dimsN N).prod
def lin : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _ :: ds, idx => idx.headD 0 * ds.prod + lin ds idx.tail
def indices : List ℕ → List (List ℕ)
  | [] => [[]]
  | d :: ds => (List.range d).flatMap fun i => (indices ds).map (i :: ·)
def offN (P : Prog) (N a : ℕ) : ℕ := N + ((P.decls.take a).map (Decl.sizeN · N)).sum
def Ref.resolve (P : Prog) (N a cur : ℕ) (σ : List ℕ) : Ref → Option ℕ
  | .inp e => if e.eval N σ < N then some (e.eval N σ) else none
  | .arr b es =>
    match P.decls[b]? with
    | none => none
    | some d =>
      let idx := es.map (E.eval N σ)
      if List.Forall₂ (· < ·) idx (d.dimsN N) ∧ (b < a ∨ (b = a ∧ lin (d.dimsN N) idx < cur))
      then some (offN P N b + lin (d.dimsN N) idx) else none
def Body.gate (P : Prog) (N a cur : ℕ) (σ : List ℕ) : Body → KarpLiptonOM.Gate
  | .const b => .const b
  | .not r =>
    match r.resolve P N a cur σ with
    | some i => .not i
    | none => .const false
  | .and r s =>
    match r.resolve P N a cur σ, s.resolve P N a cur σ with
    | some i, some j => .and i j
    | _, _ => .const false
  | .or r s =>
    match r.resolve P N a cur σ, s.resolve P N a cur σ with
    | some i, some j => .or i j
    | _, _ => .const false
  | .ite e₁ e₂ t f => if e₁.eval N σ < e₂.eval N σ then t.gate P N a cur σ else f.gate P N a cur σ
def gatesN (P : Prog) (N : ℕ) : List KarpLiptonOM.Gate :=
  (P.decls.zipIdx).flatMap fun da =>
    (indices (da.1.dimsN N)).map fun idx => da.1.body.gate P N da.2 (lin (da.1.dimsN N) idx) idx
def outSize (P : Prog) (N : ℕ) : ℕ :=
  match P.decls[P.out]? with
  | some d => d.sizeN N
  | none => 0
def sanitize (N : ℕ) (gs : List KarpLiptonOM.Gate) : List KarpLiptonOM.Gate :=
  gs.mapIdx fun i g => if ∀ r ∈ g.refs, r < N + i then g else .const false
theorem sanitize_wf (N : ℕ) (gs : List KarpLiptonOM.Gate) :
    ∀ (g : ℕ) (hg : g < (sanitize N gs).length), ∀ i ∈ ((sanitize N gs)[g]).refs, i < N + g := by
  intro g hg i hi
  simp only [sanitize, List.getElem_mapIdx] at hi
  split_ifs at hi with h
  · exact h i hi
  · simp [KarpLiptonOM.Gate.refs] at hi
def mkCircuit (N : ℕ) (gs : List KarpLiptonOM.Gate) : KarpLiptonOM.Circuit N :=
  ⟨sanitize N gs, sanitize_wf N gs⟩
def circuitOf (P : Prog) (N : ℕ) : BooleanCircuit N :=
  (List.range (outSize P N)).map fun j =>
    mkCircuit N (gatesN P N ++ [.or (offN P N P.out + j) (offN P N P.out + j)])
def Ref.exprs : Ref → List E
  | .inp e => [e]
  | .arr _ es => es
def Body.exprs : Body → List E
  | .const _ => []
  | .not r => r.exprs
  | .and r s => r.exprs ++ s.exprs
  | .or r s => r.exprs ++ s.exprs
  | .ite a b t f => a :: b :: (t.exprs ++ f.exprs)
def BoundedBy (P : Prog) (N B : ℕ) : Prop :=
  N + (gatesN P N).length + 2 < B ∧
  (∀ d ∈ P.decls, ∀ e ∈ d.dims, e.maxv N [] < B) ∧
  (∀ d ∈ P.decls, ∀ k, ((d.dimsN N).drop k).prod < B) ∧
  (∀ d ∈ P.decls, ∀ idx ∈ indices (d.dimsN N), ∀ e ∈ d.body.exprs, e.maxv N idx < B)
end UC
end CommutativeRankNC.Approximation


