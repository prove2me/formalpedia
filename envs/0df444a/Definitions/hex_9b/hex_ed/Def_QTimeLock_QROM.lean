-- Prove2me | Definitions.hex_9b.hex_ed.Def_QTimeLock_QROM
-- name    : QTimeLock_QROM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:56.073458+00:00
-- url     : https://prove2.me/theorems/9bed8e39-9d37-508b-b881-a989022aa43b
-- title:
--   Quantum random oracle model: oracles, parallel query rounds, unbounded oracle adversaries
-- statement:
--   **Section 2.1 (quantum random oracle model).** A family of oracles $H_o:\{0,1\}^{\mathrm{In}(o)}\to\{0,1\}^{\mathrm{Out}(o)}$ is indexed by a finite set of names $o$. The query operator is
--   $$O_H|x\rangle|y\rangle=|x\rangle|y\oplus H(x)\rangle .$$
--   A **query round** is a layer of parallel oracle calls on pairwise disjoint wires; each call names a single oracle, so a query never superposes different oracles. A random oracle is the uniform distribution on all oracle families.
--
--   A **quantum oracle adversary with $r$ query rounds** has an arbitrary number $q$ of qubits. It embeds its quantum input by an arbitrary isometry $V$, then for each round $t<r$ applies the query layer $O_t$ followed by an arbitrary unitary $U_t$, and finally measures an arbitrary POVM $\{M_o\}$. Its output distribution on input $\rho$ with oracles $H$ is
--   $$\Pr[A^H(\rho)=o]=\mathrm{Tr}\big(M_o\,W\rho W^\dagger\big),\qquad W=U_{r-1}O_{r-1}\cdots U_0O_0V .$$
--   It makes **$r$ rounds of $p$-parallel queries** if each layer has at most $p$ calls, and **at most $p$ parallel queries to each oracle** if each layer has at most $p$ calls to every single oracle.
--
--   This is the adversary model of Definition 2.3 and Lemmas 5.4–5.6 ("computationally unbounded").
--
--   **Formalization Note** Arbitrary workspace, intermediate measurements and quantum channels are covered by purification and deferred measurement; the oracle names of each layer are fixed, as in the $O_H^{\otimes p}$ reading of Section 2.1.
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, p. 9, Section 2.1; Definition 2.3

import Mathlib
import Definitions.hex_fc.hex_83.Def_QTimeLock_Basic

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace QTimeLock

/-! # Quantum random oracle model with parallel query rounds (Section 2.1, p. 9)

A family of oracles is indexed by `O`; oracle `o` maps bit strings `{0,1}^{In o}` to bit strings
`{0,1}^{Out o}`. The query operator is `O_H|x⟩|y⟩ = |x⟩|y ⊕ H(x)⟩` (p. 9). A **query round** is a
layer of parallel oracle calls on pairwise disjoint wires; each call names one oracle, so a query
never superposes different oracles ("When multiple oracles are available, superposition queries
across different oracles are not allowed", p. 9). A random oracle is the uniform distribution on the
finite set of all oracle families. -/

/-- A family of oracles with finite bit-string domains and ranges: oracle `o : O` maps
`{0,1}^{In o} → {0,1}^{Out o}`. -/
structure OracleSpec where
  O : Type
  In : O → Type
  Out : O → Type
  [fO : Fintype O]
  [dO : DecidableEq O]
  [fIn : ∀ o, Fintype (In o)]
  [dIn : ∀ o, DecidableEq (In o)]
  [fOut : ∀ o, Fintype (Out o)]
  [dOut : ∀ o, DecidableEq (Out o)]

attribute [instance] OracleSpec.fO OracleSpec.dO OracleSpec.fIn OracleSpec.dIn OracleSpec.fOut
  OracleSpec.dOut

/-- An instantiation of the oracles: `H o : {0,1}^{In o} → {0,1}^{Out o}` for every `o`. The random
oracle is the uniform distribution on this finite type. -/
abbrev OracleFn (S : OracleSpec) := (o : S.O) → (S.In o → ZMod 2) → (S.Out o → ZMod 2)

/-- `𝔼_H f(H)`: the average over a uniformly random oracle family. -/
def oracleAvg (S : OracleSpec) (f : OracleFn S → ℝ) : ℝ := avg f

/-- One oracle call inside a query round on a register with wires `W`: oracle `o`, its input wires
`inW` (the query register `x`) and its output wires `outW` (the answer register `y`). -/
structure Call (S : OracleSpec) (W : Type) where
  o : S.O
  inW : S.In o → W
  outW : S.Out o → W

/-- The list of all wires a call touches (input wires, then output wires). -/
def Call.wires {S : OracleSpec} {W : Type} (c : Call S W) : List W :=
  (Finset.univ.val.toList.map c.inW) ++ (Finset.univ.val.toList.map c.outW)

/-- A query round (a layer of parallel calls) is well formed if no wire is used twice, inside one
call or across two calls. -/
def LayerWF {S : OracleSpec} {W : Type} (L : List (Call S W)) : Prop :=
  (L.flatMap Call.wires).Nodup

/-- The classical action of one call on a computational basis state `x ∈ {0,1}^W`:
`y ↦ y ⊕ H_o(x_{inW})` on the output wires, every other wire unchanged. -/
def callFn {S : OracleSpec} {W : Type} [DecidableEq W] (H : OracleFn S) (c : Call S W)
    (x : Qb W) : Qb W :=
  fun w => x w + ∑ j, if c.outW j = w then H c.o (fun i => x (c.inW i)) j else 0

/-- The classical action of a query round (its calls applied one after the other; for a well-formed
round the calls commute). -/
def layerFn {S : OracleSpec} {W : Type} [DecidableEq W] (H : OracleFn S) (L : List (Call S W))
    (x : Qb W) : Qb W :=
  L.foldl (fun y c => callFn H c y) x

/-- The unitary of a query round: the permutation matrix `|x⟩ ↦ |layerFn H L x⟩`, i.e.
`⊗_{calls} O_{H_o}` on the calls' wires and the identity elsewhere. -/
def layerMat {S : OracleSpec} {W : Type} [Fintype W] [DecidableEq W] (H : OracleFn S)
    (L : List (Call S W)) : Matrix (Qb W) (Qb W) ℂ :=
  Matrix.of fun y x => if y = layerFn H L x then 1 else 0

/-- **Quantum oracle adversary with `r` query rounds** (Section 2.1, p. 9; Definition 2.3; Lemmas
5.3–5.6: "computationally unbounded"). The adversary has a register of `q` qubits (arbitrary
finite workspace). It receives a quantum input on the register `Z` and embeds it by an arbitrary
isometry `V` (arbitrary preprocessing and ancillas); then, for each round `t < r`, it applies the
query round `layers t` and an arbitrary unitary `U t`; finally it measures an arbitrary POVM `M`
with outcomes in `Out`. Mid-circuit measurements and channels are covered by purification and
deferred measurement. The number of calls per round is constrained separately (query width). -/
structure QAdv (S : OracleSpec) (Z : Type) [Fintype Z] [DecidableEq Z] (Out : Type) [Fintype Out]
    (r : ℕ) where
  q : ℕ
  V : Matrix (Qb (Fin q)) Z ℂ
  layers : Fin r → List (Call S (Fin q))
  U : Fin r → Matrix (Qb (Fin q)) (Qb (Fin q)) ℂ
  M : Out → Matrix (Qb (Fin q)) (Qb (Fin q)) ℂ
  isom : Vᴴ * V = 1
  unitary : ∀ t, IsUnitary (U t)
  wf : ∀ t, LayerWF (layers t)
  povm : IsPOVM M

namespace QAdv

variable {S : OracleSpec} {Z : Type} [Fintype Z] [DecidableEq Z] {Out : Type} [Fintype Out]
  {r : ℕ}

/-- The overall linear map `U_{r−1} O_{r−1} ⋯ U_0 O_0 V` of the adversary with oracle `H`
(`O_t` the query round `t`). -/
def runOp (A : QAdv S Z Out r) (H : OracleFn S) : Matrix (Qb (Fin A.q)) Z ℂ :=
  (List.finRange r).foldl (fun acc t => A.U t * layerMat H (A.layers t) * acc) A.V

/-- `Pr[A^H(ρ) = o]`: the probability that the adversary with oracle `H` and input state `ρ`
outputs `o`. -/
def outProb (A : QAdv S Z Out r) (H : OracleFn S) (ρ : Matrix Z Z ℂ) (o : Out) : ℝ :=
  probOf (A.M o) (A.runOp H * ρ * (A.runOp H)ᴴ)

/-- Every query round makes at most `p` oracle calls in total (`r` rounds of `p`-parallel
queries, p. 9; unused slots of a round are simply absent). -/
def WidthLE (A : QAdv S Z Out r) (p : ℕ) : Prop := ∀ t, (A.layers t).length ≤ p

/-- Every query round makes at most `p` calls to each individual oracle (Corollary 5.5: "at most
`p` parallel queries to each `H_i`"). -/
def WidthEachLE (A : QAdv S Z Out r) (p : ℕ) : Prop :=
  ∀ t (o : S.O), ((A.layers t).filter fun c => decide (c.o = o)).length ≤ p

end QAdv

end QTimeLock


