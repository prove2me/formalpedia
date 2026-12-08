-- Prove2me | Definitions.hex_c0.hex_6c.Def_OptLindbladSim_Reuse
-- name    : OptLindbladSim_Reuse
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:52:43.559572+00:00
-- url     : https://prove2.me/theorems/c06cd745-0420-577d-960b-df95f889a442
-- title:
--   The reuse circuit U_N and reuse map P_N (67)-(68), and circuits with black-box calls to S
-- statement:
--   For a public space $P$, a private space $K$, an operator $S$ on $P\oplus K$, an embedding $\psi\mapsto\psi_0$ and $N\ge1$: `IsUniformPrep F` says $F$ is unitary with $F|0\rangle=N^{-1/2}\sum_{\ell<N}|\ell\rangle$. On $(\mathbb C^N\otimes P)\oplus K$, $S^{(\ell)}$ applies $S$ to $(|\ell\rangle\otimes P)\oplus K$ and the identity to the other copies; $U_N=(F^\dagger\otimes I\oplus I_K)S^{(N-1)}\cdots S^{(0)}(F\otimes I\oplus I_K)$; $P_N=\jmath_{\rm out}^\dagger U_N\jmath_{\rm in}$ with $\jmath_{\rm in}\psi=(|0\rangle\otimes\psi_0)\oplus0$ and $\jmath_{\rm out}\varphi=(|0\rangle\otimes\varphi)\oplus0$ (68).
--
--   An `SCircuit` with $r$ calls is $A_r(cS)A_{r-1}\cdots(cS)A_0$ on $\mathbb C^2\otimes(P\oplus K)\otimes\mathbb C^C$, where $cS=|0\rangle\langle0|\otimes I+|1\rangle\langle1|\otimes S\otimes I_C$ and the factors $A_i$ do not depend on $S$ (`IsUnitaryCircuit`: all $A_i$ unitary). This is the meaning of "uses at most $R$ calls to $S$".
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Sections 5-6, (67)-(68), (74)-(75), pp. 22-26

import Definitions.hex_0d.hex_bb.Def_OptLindbladSim_GlobalTransducer

/-!
Chen, Gao, Wang, Zhou, arXiv:2609.18757v2, Section 5, (67)-(68), pp. 22-23, and Section 6.1, p. 25-26:
the reuse circuit `U_N` and the reuse map `P_N`, and the black-box model "a unitary that uses at
most `R` calls to `S`".

**Formalization Note** The reuse circuit acts on `(H_M ⊗ H_J) ⊕ K` with `H_M = ℂ^N` (labels
`ℓ < N`): `U_N = (F_N† ⊗ I ⊕ I_K) S^{(N−1)} ⋯ S^{(0)} (F_N ⊗ I ⊕ I_K)`, where `S^{(ℓ)}` applies `S` to
`(|ℓ⟩_M ⊗ H_J) ⊕ K` and the identity to the other public copies. `P_N = ȷ_out† U_N ȷ_in` with
`ȷ_in ψ = (|0⟩_M ⊗ ψ_0) ⊕ 0` and `ȷ_out φ = (|0⟩_M ⊗ φ) ⊕ 0` (68). The public space, the private
space and the embedding `ψ ↦ ψ_0` are parameters (`P`, `K`, `e0`), so the same definition serves the
time-independent and the time-dependent transducers. A unitary "using at most `R` calls to `S`" is
`A_r (cS) A_{r−1} ⋯ (cS) A_0` with `r ≤ R`, the `A_i` unitaries chosen independently of `S`, and `cS`
the controlled `S ⊗ I_C` (control qubit first); any embedding of a controlled call can be moved
into this form by oracle-independent basis changes absorbed in the `A_i`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Matrix ComplexConjugate Kronecker

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

variable {P K ι : Type} [Fintype P] [Fintype K] [Fintype ι]
  [DecidableEq P] [DecidableEq K] [DecidableEq ι]

/-- `F_N` prepares the uniform superposition: unitary and `F_N|0⟩ = N^{−1/2} Σ_{ℓ<N} |ℓ⟩`. -/
def IsUniformPrep {N : ℕ} (F : Op (Fin N)) : Prop :=
  unitary F ∧ ∀ (ℓ : Fin N) (h : 0 < N), F ℓ ⟨0, h⟩ = ((Real.sqrt N : ℝ) : ℂ)⁻¹

/-- `(F_N ⊗ I_{H_J}) ⊕ I_K`. -/
def Fhat {N : ℕ} (F : Op (Fin N)) : Op ((Fin N × P) ⊕ K) :=
  Matrix.fromBlocks (F ⊗ₖ (1 : Op P)) 0 0 1

/-- `S^{(ℓ)}`: `S` on `(|ℓ⟩_M ⊗ H_J) ⊕ K`, the identity on the other public copies. -/
def Scall {N : ℕ} (S : Op (P ⊕ K)) (ℓ : Fin N) : Op ((Fin N × P) ⊕ K) :=
  Matrix.of fun o i => match o, i with
  | .inl (a, x), .inl (b, y) =>
      if a = ℓ ∧ b = ℓ then S (.inl x) (.inl y) else if a = b ∧ a ≠ ℓ ∧ x = y then 1 else 0
  | .inl (a, x), .inr k => if a = ℓ then S (.inl x) (.inr k) else 0
  | .inr k, .inl (b, y) => if b = ℓ then S (.inr k) (.inl y) else 0
  | .inr k, .inr k' => S (.inr k) (.inr k')

/-- The reuse unitary `U_N` (Section 5, p. 23). -/
def reuseU {N : ℕ} (S : Op (P ⊕ K)) (F : Op (Fin N)) : Op ((Fin N × P) ⊕ K) :=
  (Fhat (K := K) F)ᴴ * ((List.finRange N).map (Scall S)).reverse.prod * Fhat (K := K) F

/-- `ȷ_in ψ = (|0⟩_M ⊗ ψ_0) ⊕ 0`, with `ψ_0 = e0 ψ`. -/
def jin {N : ℕ} (e0 : Matrix P ι ℂ) : Matrix ((Fin N × P) ⊕ K) ι ℂ :=
  fun o y => match o with
  | .inl (a, x) => if a.val = 0 then e0 x y else 0
  | .inr _ => 0

/-- `ȷ_out φ = (|0⟩_M ⊗ φ) ⊕ 0`. -/
def jout {N : ℕ} : Matrix ((Fin N × P) ⊕ K) P ℂ :=
  fun o y => match o with
  | .inl (a, x) => if a.val = 0 ∧ x = y then 1 else 0
  | .inr _ => 0

/-- The reuse map `P_N = ȷ_out† U_N ȷ_in : H_S → H_J` (68). -/
def reuseP {N : ℕ} (S : Op (P ⊕ K)) (e0 : Matrix P ι ℂ) (F : Op (Fin N)) : Matrix P ι ℂ :=
  let jo : Matrix ((Fin N × P) ⊕ K) P ℂ := jout
  let ji : Matrix ((Fin N × P) ⊕ K) ι ℂ := jin e0
  joᴴ * (reuseU S F * ji)

/-- The controlled call `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ S ⊗ I_C` on `ℂ² ⊗ X ⊗ C`. -/
def ctrlS {X : Type} (C : Type) [DecidableEq X] [DecidableEq C] (S : Op X) : Op (Bool × X × C) :=
  fun o i =>
    if o.1 = i.1 then
      (if o.1 = true then (if o.2.2 = i.2.2 then S o.2.1 i.2.1 else 0)
       else (if o.2 = i.2 then 1 else 0))
    else 0

/-- A circuit with black-box calls to an operator on `X`: `calls` controlled calls interleaved
with the matrices `A 0, …, A calls`, which do not depend on the called operator. -/
structure SCircuit (X C : Type) where
  /-- The number of calls. -/
  calls : ℕ
  /-- The call-independent factors `A_0, …, A_r`. -/
  A : Fin (calls + 1) → Op (Bool × X × C)

/-- The call-independent factors are unitary. -/
def SCircuit.IsUnitaryCircuit {X C : Type} [Fintype X] [Fintype C] [DecidableEq X] [DecidableEq C]
    (c : SCircuit X C) : Prop :=
  ∀ i, unitary (c.A i)

/-- `A_r (cS) A_{r−1} ⋯ (cS) A_0`. -/
def SCircuit.eval {X C : Type} [Fintype X] [Fintype C] [DecidableEq X] [DecidableEq C]
    (c : SCircuit X C) (S : Op X) : Op (Bool × X × C) :=
  (List.ofFn fun i : Fin c.calls => c.A i.succ * ctrlS C S).reverse.prod * c.A 0

end OptLindbladSim


