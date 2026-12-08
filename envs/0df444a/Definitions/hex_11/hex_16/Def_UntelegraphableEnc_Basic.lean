-- Prove2me | Definitions.hex_11.hex_16.Def_UntelegraphableEnc_Basic
-- name    : UntelegraphableEnc_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:10.887769+00:00
-- url     : https://prove2.me/theorems/1116ab7b-7c34-5fd9-942a-5a0f08eaf65a
-- title:
--   Section 2 substrate — operator and trace norms, states, POVMs, channels, tensor products, the classes ℳ and ℰ, isometry closure, negligible functions
-- statement:
--   All Hilbert spaces are finite-dimensional (Section 2, p. 7): $H=\mathbb C^X$ for a finite set $X$, operators are $X\times X$ complex matrices, and tensor products are indexed by products of index sets.
--
--   * $\|A\|$ is the **operator norm** and $\|A\|_{\mathrm{Tr}}=\tfrac12\|A\|_1=\tfrac12\operatorname{Tr}\sqrt{A^*A}$ the **trace norm** (p. 8).
--   * A **state** is a positive semidefinite operator of unit trace; a **POVM** is a finite family of positive semidefinite operators summing to $I$ (p. 8).
--   * $\Phi:B(H)\to B(K)$ is **completely positive** if $\Phi\otimes\mathrm{id}_k$ is positive for every $k$, **trace preserving** if $\operatorname{Tr}\Phi(\rho)=\operatorname{Tr}\rho$; a **channel** is CPTP (p. 8).
--   * $\bigotimes_j A_j$ and $A^{\otimes t}$ are the tensor product of a finite family and the $t$-th tensor power ($A^{\otimes0}=1$).
--   * The receivers' space of $s$ receivers is $B_0\otimes\cdots\otimes B_{s-1}$ with $B_i=\mathbb C^{b_i}$. A **class of channels** $\mathcal F$ is a predicate on linear maps from $B(\mathbb C^X)$, for any finite $X$, to the receivers' space, for any $s$ and $b$.
--   * $\mathcal M$ (**measurement channels**, Definition 4): $\Phi(\rho)=\sum_x\operatorname{Tr}[P_x\rho]\,|x\rangle\langle x|$ for a POVM $\{P_x\}$ indexed by a product orthonormal basis $|x\rangle=W_0|x_0\rangle\otimes\cdots\otimes W_{s-1}|x_{s-1}\rangle$ ($W_i$ unitary).
--   * $\mathcal E$ (**entanglement-breaking channels**, Lemma 1): $(\mathrm{id}_k\otimes\Phi)(\rho)$ is separable for every $k$ and every state $\rho$.
--   * $\mathcal F$ is **closed under** $\Phi\mapsto\Phi(V\cdot V^*)$ **for every isometry** $V$ (Theorems 19, 20) if, whenever $V^*V=I$ and $\Phi\in\mathcal F$, the map $\rho\mapsto\Phi(V\rho V^*)$ is in $\mathcal F$.
--   * A function $\eta:\mathbb N\to\mathbb R$ is **negligible** if for every $c$, eventually $|\eta(\lambda)|<\lambda^{-c}$.
--
--   **Formalization Note** Complete positivity puts the reference factor first, $\mathrm{id}_k\otimes\Phi$, which is equivalent. Separability is the published `WildeQIT.IsSeparable`. The paper leaves $\mathcal M$ undefined beyond "the set of all measurement channels"; the form above is the one of Lemma 1's converse, with a product basis for several receivers. Matrix integrals are entrywise.
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Section 2, pp. 7–8; Definition 4, p. 9

import Mathlib
import Definitions.hex_1a.hex_22.Def_WildeQIT_IsSeparable

/-!
# Quantum-information substrate: norms, states, POVMs, channels, channel classes

Broadbent, Culf, Rochette, *Optimal Untelegraphable Encryption and Implications for Uncloneable
Encryption*, arXiv:2510.00903v1, Section 2 (Preliminaries), pp. 7–8, and Definition 4, p. 9.

All Hilbert spaces are finite-dimensional (p. 7): a Hilbert space is `ℂ^X` for a finite index type
`X`, operators are `Matrix X X ℂ`, and `ℂ^X ⊗ ℂ^Y` is indexed by `X × Y` (or by a Pi type for a
tensor product of a family).

* `opNorm` — the operator norm `‖·‖` on `B(H)` (p. 8).
* `traceNorm` — `‖X‖_Tr = ½‖X‖₁ = ½ Tr √(X*X)` (p. 8).
* `IsDensity` — a quantum state (density operator): positive semidefinite, trace one (p. 8).
* `IsPOVM`, `IsPOVMOn` — a POVM: a finite family of positive semidefinite operators summing to the
  identity (p. 8); `IsPOVMOn S` for a family indexed by the elements of a finset `S`.
* `IsCompletelyPositive`, `IsTracePreserving`, `IsChannel` — `Φ ⊗ id_k` positive for every `k`;
  `Tr Φ(ρ) = Tr ρ`; a quantum channel is CPTP (p. 8).
* `piKron`, `tensorPow` — tensor product of a finite family of operators, `t`-th tensor power.
* `RecvSpace b` — the joint space `B_0 ⊗ ⋯ ⊗ B_{s-1}` of `s` receivers with `B_i = ℂ^{b_i}`.
* `ChannelClass` — a class `F` of channels: a predicate on channels from any finite-dimensional
  input space to any receivers' space `B_0 ⊗ ⋯ ⊗ B_{s-1}`.
* `allChannels`, `measChannels` (`ℳ`, measurement channels), `ebChannels` (`ℰ`,
  entanglement-breaking channels), `IsometryClosed` (closed under `Φ ↦ Φ(V · V*)`).
* `matIntegral` — entrywise integral of a matrix-valued function.
* `Negligible` — a negligible function of the security parameter.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace UntelegraphableEnc

/-- The **operator norm** `‖A‖` of an operator on `ℂ^X` (p. 8): the norm of `A` as a continuous
linear map of the Euclidean space `ℂ^X`. -/
noncomputable def opNorm {X : Type*} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖

/-- The **trace norm** `‖A‖_Tr = ½‖A‖₁ = ½ Tr √(A*A)` (p. 8; the paper's normalisation includes
the factor `½`). The square root is taken by the continuous functional calculus of the
positive semidefinite matrix `A*A`. -/
noncomputable def traceNorm {X : Type*} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) : ℝ :=
  (1 / 2 : ℝ) * ((cfc Real.sqrt (Aᴴ * A)).trace).re

/-- A **quantum state** (density operator) on `ℂ^X`: positive semidefinite with unit trace
(p. 8). -/
def IsDensity {X : Type*} [Fintype X] (ρ : Matrix X X ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A **POVM** `{P_x}_{x ∈ Y}` on `ℂ^X`: a finite family of positive semidefinite operators summing
to the identity (p. 8). -/
def IsPOVM {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] (P : Y → Matrix X X ℂ) : Prop :=
  (∀ y, (P y).PosSemidef) ∧ ∑ y, P y = 1

/-- A POVM `{P_y}_{y ∈ S}` indexed by the elements of a finset `S` (the values of `P` outside `S`
play no role). -/
def IsPOVMOn {X Y : Type*} [Fintype X] [DecidableEq X] (S : Finset Y) (P : Y → Matrix X X ℂ) :
    Prop :=
  (∀ y ∈ S, (P y).PosSemidef) ∧ ∑ y ∈ S, P y = 1

/-- The ampliation `id_k ⊗ Φ` of a linear map `Φ : B(ℂ^X) → B(ℂ^Y)` to `B(ℂ^k ⊗ ℂ^X)`: `Φ` is
applied to every block `ρ^{i,j}` of `ρ = Σ_{i,j} |i⟩⟨j| ⊗ ρ^{i,j}`. -/
def ampliate {X Y : Type*} (k : ℕ) (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ)
    (ρ : Matrix (Fin k × X) (Fin k × X) ℂ) : Matrix (Fin k × Y) (Fin k × Y) ℂ :=
  fun p q => Φ (fun x x' => ρ (p.1, x) (q.1, x')) p.2 q.2

/-- **Complete positivity** (p. 8): `Φ ⊗ id_k` maps positive semidefinite operators to positive
semidefinite operators for every `k ∈ ℕ` (the reference factor is written first). -/
def IsCompletelyPositive {X Y : Type*} [Fintype X] [Fintype Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : Prop :=
  ∀ (k : ℕ) (ρ : Matrix (Fin k × X) (Fin k × X) ℂ), ρ.PosSemidef → (ampliate k Φ ρ).PosSemidef

/-- **Trace preservation** (p. 8): `Tr Φ(ρ) = Tr ρ` for all `ρ`. -/
def IsTracePreserving {X Y : Type*} [Fintype X] [Fintype Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : Prop :=
  ∀ ρ : Matrix X X ℂ, (Φ ρ).trace = ρ.trace

/-- A **quantum channel** (p. 8): a completely positive, trace-preserving linear map. -/
def IsChannel {X Y : Type*} [Fintype X] [Fintype Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ

/-- Conjugation `ρ ↦ V ρ V*` by a matrix `V : ℂ^X → ℂ^Y`, as a linear map `B(ℂ^X) → B(ℂ^Y)`. -/
def conjMap {X Y : Type*} [Fintype X] (V : Matrix Y X ℂ) :
    Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ where
  toFun ρ := V * ρ * Vᴴ
  map_add' ρ σ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp

/-- The tensor product `⊗_{j ∈ J} A_j` of a finite family of operators `A_j` on `ℂ^{κ_j}`, as an
operator on `ℂ^{Π_j κ_j}`: entry `(x, y)` is `Π_j (A_j)_{x_j, y_j}`. -/
def piKron {J : Type*} [Fintype J] {κ : J → Type*} (A : (j : J) → Matrix (κ j) (κ j) ℂ) :
    Matrix ((j : J) → κ j) ((j : J) → κ j) ℂ :=
  fun x y => ∏ j, A j (x j) (y j)

/-- The `t`-th tensor power `A^{⊗t}` of an operator on `ℂ^X`, an operator on `(ℂ^X)^{⊗t} = ℂ^{X^t}`;
`A^{⊗0}` is the `1 × 1` identity. -/
def tensorPow {X : Type*} (t : ℕ) (A : Matrix X X ℂ) : Matrix (Fin t → X) (Fin t → X) ℂ :=
  fun x y => ∏ j, A (x j) (y j)

/-- The joint space `B_0 ⊗ ⋯ ⊗ B_{s-1}` of `s` receivers with `B_i = ℂ^{b_i}`: indexed by tuples
`(x_0, …, x_{s-1})` with `x_i ∈ [b_i]`. -/
abbrev RecvSpace {s : ℕ} (b : Fin s → ℕ) : Type := (i : Fin s) → Fin (b i)

/-- A **class of channels** `F`: a predicate on linear maps from `B(H)`, for any finite-dimensional
input space `H = ℂ^X`, to `B(B_0 ⊗ ⋯ ⊗ B_{s-1})`, for any number `s` of receivers of any finite
dimensions `b`. (Definition 3, p. 9, takes `Φ ∈ F`; Theorems 19 and 20 apply a closure property of
`F` across input dimensions.) -/
def ChannelClass : Type 1 :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {s : ℕ} (b : Fin s → ℕ),
    (Matrix X X ℂ →ₗ[ℂ] Matrix (RecvSpace b) (RecvSpace b) ℂ) → Prop

/-- The class of **all** linear maps (channels are required separately in the definition of an
attack, so this is the class of all channels; Definition 3: "F is omitted when it is the set of all
channels"). -/
def allChannels : ChannelClass := fun _ _ => True

/-- The class `ℳ` of **measurement channels** (Definition 4, p. 9; form fixed by Lemma 1, p. 11):
`Φ(ρ) = Σ_x Tr[P_x ρ] |x⟩⟨x|` for a POVM `{P_x}` on the input space indexed by an orthonormal basis
`{|x⟩}` of the output space. For several receivers the basis is a product basis
`|x⟩ = |e^0_{x_0}⟩ ⊗ ⋯ ⊗ |e^{s-1}_{x_{s-1}}⟩` with `|e^i_j⟩ = W_i|j⟩` for a unitary `W_i` on `B_i`, so
that every receiver holds a classical outcome. -/
def measChannels : ChannelClass := fun {X} _ _ {s} b Φ =>
  ∃ (P : RecvSpace b → Matrix X X ℂ) (W : (i : Fin s) → Matrix.unitaryGroup (Fin (b i)) ℂ),
    IsPOVM P ∧ ∀ ρ : Matrix X X ℂ,
      Φ ρ = ∑ x : RecvSpace b, (P x * ρ).trace •
        piKron (fun i => (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ) * Matrix.single (x i) (x i) 1 *
          star (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ))

/-- A linear map `Φ : B(ℂ^X) → B(ℂ^Y)` is **entanglement breaking** (standard definition): for every
finite reference system `ℂ^k` and every state `ρ` on `ℂ^k ⊗ ℂ^X`, `(id_k ⊗ Φ)(ρ)` is separable
(`WildeQIT.IsSeparable`: a convex combination of products of pure states). -/
def IsEntanglementBreaking {X Y : Type} [Fintype X] [Fintype Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : Prop :=
  ∀ (k : ℕ) (ρ : Matrix (Fin k × X) (Fin k × X) ℂ), IsDensity ρ →
    WildeQIT.IsSeparable (ampliate k Φ ρ)

/-- The class `ℰ` of **entanglement-breaking channels** (Lemma 1, p. 11). -/
def ebChannels : ChannelClass := fun _ Φ => IsEntanglementBreaking Φ

/-- A class `F` is **closed under `Φ ↦ Φ(V · V*)` for every isometry `V`** (Theorems 19, 20,
pp. 31, 33): if `V : ℂ^X → ℂ^Y` satisfies `V*V = I` and `Φ ∈ F` has input space `ℂ^Y`, then
`ρ ↦ Φ(V ρ V*)` (input space `ℂ^X`) is in `F`. -/
def IsometryClosed (F : ChannelClass) : Prop :=
  ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {s : ℕ}
    (b : Fin s → ℕ) (V : Matrix Y X ℂ), Vᴴ * V = 1 →
    ∀ Φ : Matrix Y Y ℂ →ₗ[ℂ] Matrix (RecvSpace b) (RecvSpace b) ℂ,
      F b Φ → F b (Φ.comp (conjMap V))

/-- The entrywise integral `∫ f(x) dμ(x)` of a matrix-valued function. -/
noncomputable def matIntegral {α : Type*} [MeasurableSpace α] {X : Type*} (μ : Measure α)
    (f : α → Matrix X X ℂ) : Matrix X X ℂ :=
  fun a c => ∫ x, f x a c ∂μ

/-- A function `η : ℕ → ℝ` of the security parameter is **negligible** (used in Definition 4,
p. 10): for every `c ∈ ℕ`, eventually `|η(λ)| < λ^{-c}`. -/
def Negligible (η : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∃ Λ : ℕ, ∀ l : ℕ, Λ ≤ l → |η l| < 1 / (l : ℝ) ^ c

end UntelegraphableEnc


