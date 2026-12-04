-- Prove2me | Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
-- name    : PNPMission_Reductions
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T11:48:53.4314+00:00
-- url     : https://prove2.me/theorems/654d092d-d926-5a94-a252-8119b6df63f2
-- title:
--   Reductions between 3SAT, MAX-XOROR and MAX-E3SAT
-- statement:
--   Constructions for three reductions between constraint satisfaction problems on clauses of three literals, built on the clauses, literal values and gadget $\Xi$ of `PNP_ThmMain_Defs`.
--
--   **3SAT to MAX-XOROR.** A 3SAT clause $x\vee y\vee z$ is replaced by the three MAX-XOROR clauses $x\vee(\bar y\oplus a)$, $y\vee(a\oplus b)$, $z\vee(\bar y\oplus b)$, where $a,b$ are literals (of signs given by `sg`) of two fresh variables private to the clause; `psiBlock` is the block replacing clause $i$, `orClause`/`satVal` count satisfied 3SAT clauses, `psiVal` counts satisfied clauses of the image $\Psi(\Phi)$, and `SatOpt`, `PsiOpt` state that a number is the optimum.
--
--   **MAX-XOROR to MAX-E3SAT.** A MAX-XOROR clause $x\vee(y\oplus z)$ is replaced by the two 3SAT clauses $x\vee y\vee z$ and $x\vee\bar y\vee\bar z$ on the same variables (`xsatGadgetClauses`); `xorVal` and `xsatVal` count satisfied clauses of an instance $\Theta$ and of its image $\Lambda(\Theta)$, and `XorOpt`, `XsatOpt` are the optima.
--
--   **MAX NAE-3SAT to MAX-E3SAT.** The composition $\Lambda(\Xi(\Phi))$: each of the four clauses of the gadget block of clause $i$ is replaced by its two 3SAT clauses (`naeSatBlock`, eight clauses per source clause); `naeSatVal` counts satisfied clauses and `NaeSatOpt` is the optimum.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L167, Sections 5–7 (A Reduction from 3SAT to MAX-XOROR; A Reduction from MAX-XOROR to MAX-E3SAT; The Composed Reduction from MAX NAE-3SAT to MAX-E3SAT); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs

/-!
# Reductions between 3SAT, MAX-XOROR and MAX NAE-3SAT

* `PNP.ThreeSat`: a 3SAT clause `x ∨ y ∨ z` is replaced by the MAX-XOROR clauses
  `x ∨ (¬y ⊕ a)`, `y ∨ (a ⊕ b)`, `z ∨ (¬y ⊕ b)` with fresh `a, b` (the instance `Ψ(Φ)`).
* `PNP.XororSat`: a MAX-XOROR clause `x ∨ (y ⊕ z)` is replaced by the 3SAT clauses
  `x ∨ y ∨ z` and `x ∨ ¬y ∨ ¬z` (the instance `Λ(Θ)`).
* `PNP.NaeSat`: the composition `Λ(Ξ(Φ))` of the gadget `Ξ` from MAX NAE-3SAT to MAX-XOROR with `Λ`.
-/

open PNP.Gadget PNP.Semantics

namespace PNP.ThreeSat

/-- The negation of a literal. -/
def negLit {V : Type*} (l : V × Bool) : V × Bool := (l.1, !l.2)

/-- The three clauses `x ∨ (¬y ⊕ a)`, `y ∨ (a ⊕ b)`, `z ∨ (¬y ⊕ b)`. -/
def satGadgetClauses {V : Type*} (x y z a b : V × Bool) : List (Clause V) :=
  [(x, negLit y, a), (y, a, b), (z, negLit y, b)]

/-- The three clauses of `Ψ(Φ)` that replace clause `i` of `Φ`; the fresh literals are the fresh
variables `(i, 0)` and `(i, 1)` of `Target V m`, with signs `sg i 0` and `sg i 1`. -/
def psiBlock {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool) (i : Fin m) :
    List (Clause (Target V m)) :=
  satGadgetClauses (liftLit (Φ i).1) (liftLit (Φ i).2.1) (liftLit (Φ i).2.2)
    (freshLit m i 0 (sg i 0)) (freshLit m i 1 (sg i 1))

/-- A 3SAT clause is worth `1` when one of its three literals is true. -/
def orClause {V : Type*} (σ : V → Bool) (c : Clause V) : ℕ :=
  (litVal σ c.1 || litVal σ c.2.1 || litVal σ c.2.2).toNat

/-- Number of clauses of the 3SAT instance `Φ` satisfied by `σ`. -/
def satVal {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (σ : V → Bool) : ℕ :=
  ∑ i : Fin m, orClause σ (Φ i)

/-- Number of clauses of block `i` of `Ψ(Φ)` satisfied by `τ`. -/
def psiBlockVal {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) (i : Fin m) : ℕ :=
  ((psiBlock Φ sg i).map (xorOrClause τ)).sum

/-- Number of clauses of `Ψ(Φ)` satisfied by `τ`. -/
def psiVal {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) : ℕ :=
  ∑ i : Fin m, psiBlockVal Φ sg τ i

/-- `o` is the optimum of the 3SAT instance `Φ`. -/
abbrev SatOpt {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (o : ℕ) : Prop :=
  IsGreatest (Set.range (satVal Φ)) o

/-- `o` is the optimum of the MAX-XOROR instance `Ψ(Φ)`. -/
abbrev PsiOpt {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool) (o : ℕ) :
    Prop :=
  IsGreatest (Set.range (psiVal Φ sg)) o

end PNP.ThreeSat

namespace PNP.XororSat

open PNP.ThreeSat

/-- The two 3SAT clauses `x ∨ y ∨ z` and `x ∨ ¬y ∨ ¬z` replacing the clause `x ∨ (y ⊕ z)`. -/
def xsatGadgetClauses {V : Type*} (c : Clause V) : List (Clause V) :=
  [c, (c.1, negLit c.2.1, negLit c.2.2)]

/-- Number of clauses of the MAX-XOROR instance `Ψ` satisfied by `σ`. -/
def xorVal {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (σ : V → Bool) : ℕ :=
  ∑ i : Fin m, xorOrClause σ (Ψ i)

/-- Number of clauses of the 3SAT image `Λ(Ψ)` satisfied by `σ`. -/
def xsatVal {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (σ : V → Bool) : ℕ :=
  ∑ i : Fin m, ((xsatGadgetClauses (Ψ i)).map (orClause σ)).sum

/-- `o` is the optimum of the MAX-XOROR instance `Ψ`. -/
abbrev XorOpt {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (o : ℕ) : Prop :=
  IsGreatest (Set.range (xorVal Ψ)) o

/-- `o` is the optimum of the 3SAT image `Λ(Ψ)`. -/
abbrev XsatOpt {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (o : ℕ) : Prop :=
  IsGreatest (Set.range (xsatVal Ψ)) o

end PNP.XororSat

namespace PNP.NaeSat

open PNP.ThreeSat PNP.XororSat

/-- Number of clauses of the 3SAT image of a list `L` of MAX-XOROR clauses satisfied by `τ`. -/
def listXsatVal {W : Type*} (τ : W → Bool) (L : List (Clause W)) : ℕ :=
  ((L.flatMap xsatGadgetClauses).map (orClause τ)).sum

/-- The `8` 3SAT clauses of `Λ(Ξ(Φ))` replacing clause `i` of `Φ`. -/
def naeSatBlock {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (i : Fin m) : List (Clause (Target V m)) :=
  (xiBlock Φ sg i).flatMap xsatGadgetClauses

/-- Number of clauses of `Λ(Ξ(Φ))` satisfied by `τ`. -/
def naeSatVal {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) : ℕ :=
  ∑ i : Fin m, listXsatVal τ (xiBlock Φ sg i)

/-- `o` is the optimum of the 3SAT instance `Λ(Ξ(Φ))`. -/
abbrev NaeSatOpt {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (o : ℕ) : Prop :=
  IsGreatest (Set.range (naeSatVal Φ sg)) o

end PNP.NaeSat


