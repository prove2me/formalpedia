-- Prove2me | Definitions.hex_d3.hex_e4.Def_LeungSmithContinuity_InfDim
-- name    : LeungSmithContinuity_InfDim
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:14.740187+00:00
-- url     : https://prove2.me/theorems/d3e40df8-3085-5e4d-a87d-e51194916fec
-- title:
--   Trace-class operators, infinite-dimensional channels, their diamond norm and their capacities $C$, $Q$ (Sec. V)
-- statement:
--   Operators on $\ell^2(\iota)$ ($\iota$ a possibly infinite index set, basis $|i\rangle$) are given by their matrices $A_{ij}=\langle i|A|j\rangle$.
--
--   1. The **trace norm** $\|A\|_1\in[0,\infty]$ is the supremum of the trace norms of the finite compressions $P_sAP_s$; $A$ is **trace class** if $\|A\|_1<\infty$; $\mathrm{Tr}A=\sum_iA_{ii}$; $A$ is **positive** if every finite compression is positive semidefinite; a **state** is a positive trace-class operator of trace one.
--   2. A **channel** $T(\ell^2(\iota))\to T(\ell^2(\kappa))$ is a map that, on trace-class operators, preserves trace class, is linear and trace preserving, and is completely positive: $\Phi\otimes I_k$ maps positive trace-class operators to positive operators for every $k$.
--   3. The **diamond-norm distance** (Eq. (2)) is $\|\Phi-\Psi\|_\diamond=\sup_k\sup_X\|((\Phi-\Psi)\otimes I_k)(X)\|_1\in[0,\infty]$ over states $X$ on $\ell^2(\iota)\otimes\mathbb C^k$.
--   4. $P$ is the **tensor power** $\Phi^{\otimes n}$ if $P$ is a channel on $\ell^2(\iota^n)$ with $P(T_1\otimes\cdots\otimes T_n)=\Phi(T_1)\otimes\cdots\otimes\Phi(T_n)$ for trace-class $T_j$.
--   5. $C(\Phi)$ and $Q(\Phi)$ are Definitions 3 and 5 for these channels: codes have $K$ codewords (resp. a $K$-dimensional code subspace, the range of an isometry with orthonormal columns in $\ell^2$), decoders are channels into $\mathbb C^K$ (classical decoders have diagonal outputs), and the error criteria and rates are as in Definitions 3 and 5. The capacities are suprema in $[-\infty,\infty]$.
--
--   **Formalization Note.** Only matrix entries are used, never infinite matrix products. For a bounded operator the supremum over compressions equals $\mathrm{Tr}|A|$. The diamond norm uses finite references and states; by trace-norm continuity and the remark after Eq. (2) this is the supremum of Eq. (2). Capacities are `EReal`-valued so that $+\infty$ (possible in infinite dimension) is not a junk value.
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Sec. V (preamble), p. 7

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

/-!
# Infinite-dimensional channels, their diamond norm and their capacities `C`, `Q` (Sec. V)

Leung, Smith, *Continuity of quantum channel capacities*, arXiv:0810.4931v2, Sec. V, p. 7:
"For an infinite dimensional complex Hilbert space `H` with bounded linear operators `B(H)`, the
space of all trace class operators (subset of `B(H)` with finite trace) is denoted `T(H)`, and its
positive semidefinite subset is denoted `T₊(H)`. A quantum state is an element of `T₊(H)` with unit
trace. A quantum channel `N` from `H_in` to `H_out` is a linear map from `T(H_in)` to `T(H_out)`
that is trace-preserving and completely-positive."

## Encoding

An operator on `ℓ²(ι)` (orthonormal basis `|i⟩`, `i : ι`, `ι` possibly infinite) is represented by
its matrix `A i j = ⟨i|A|j⟩ : Matrix ι ι ℂ`; only entries are used (never infinite matrix products).
* `traceNorm A ∈ [0, ∞]` is the supremum of the trace norms of the finite compressions `P_s A P_s`
  (`s` a finite set of basis indices); for the matrix of a bounded operator this is `Tr|A|`, finite
  exactly for trace-class operators.
* `trace A = ∑ᵢ A i i`; `IsPositive A`: every finite compression is positive semidefinite.
* A **channel** `ι → κ` is a map on matrices that, on trace-class operators, preserves trace class,
  is linear, trace preserving and completely positive (`Φ ⊗ id_k` maps positive trace-class
  operators to positive operators, for every finite ancilla `ℂ^k`). Values on non-trace-class
  matrices are irrelevant.
* The **diamond norm** of Eq. (2) is the supremum over finite references `ℂ^k` and states `X` on
  `H_in ⊗ ℂ^k` of `‖((Φ − Ψ) ⊗ I)(X)‖₁` (values in `[0, ∞]`).
* `N^{⊗n}` acts on `ℓ²(Fin n → ι)`; `IsTensorPower Φ n P` says `P` is a channel with
  `P(T₁ ⊗ ⋯ ⊗ Tₙ) = Φ(T₁) ⊗ ⋯ ⊗ Φ(Tₙ)` on trace-class `Tⱼ` (this determines `P` on trace-class
  operators).
* `C` and `Q` are Definitions 3 and 5 read literally for these channels: codes are finite
  (`K` codewords; a `K`-dimensional code subspace), decoders are channels into `ℂ^K`. The
  capacities are suprema in `EReal` (they may be `+∞` for infinite-dimensional channels).
-/

noncomputable section

open scoped ENNReal ComplexOrder

namespace LeungSmithContinuity.InfDim

attribute [local instance] Classical.propDecidable

variable {ι κ : Type}

/-- Trace `Tr A = ∑ᵢ Aᵢᵢ`. -/
def trace (A : Matrix ι ι ℂ) : ℂ := ∑' i, A i i

/-- Finite compression `P_s A P_s` of `A` to the basis indices in the finite set `s`. -/
def compress (s : Finset ι) (A : Matrix ι ι ℂ) : Matrix s s ℂ := fun i j => A i j

/-- Trace norm `‖A‖₁ = Tr|A| ∈ [0, ∞]` (Eq. (1), no factor `1/2`): the supremum of the trace norms
(published `WildeQIT.traceNorm`) of the finite compressions of `A`. -/
def traceNorm (A : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨆ s : Finset ι, ENNReal.ofReal (WildeQIT.traceNorm (compress s A))

/-- `A` is (the matrix of) a trace-class operator. -/
def IsTraceClass (A : Matrix ι ι ℂ) : Prop := traceNorm A < ∞

/-- `A` is positive semidefinite: every finite compression is positive semidefinite. -/
def IsPositive (A : Matrix ι ι ℂ) : Prop := ∀ s : Finset ι, (compress s A).PosSemidef

/-- A state: a positive trace-class operator of unit trace. -/
def IsState (ρ : Matrix ι ι ℂ) : Prop := IsTraceClass ρ ∧ IsPositive ρ ∧ trace ρ = 1

/-- `Φ ⊗ I_k` on operators of `H ⊗ ℂ^k` (system first): `Φ` applied to each block
`X^{ab} = (X_{(i,a),(j,b)})_{i,j}`. -/
def ampliate (k : ℕ) (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (X : Matrix (ι × Fin k) (ι × Fin k) ℂ) :
    Matrix (κ × Fin k) (κ × Fin k) ℂ :=
  fun p q => Φ (fun a b => X (a, p.2) (b, q.2)) p.1 q.1

/-- `Φ : T(ℓ²(ι)) → T(ℓ²(κ))` is a quantum channel: on trace-class operators it preserves trace
class, is linear and trace preserving, and it is completely positive. -/
structure IsChannel (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) : Prop where
  traceClass : ∀ T, IsTraceClass T → IsTraceClass (Φ T)
  map_add : ∀ S T, IsTraceClass S → IsTraceClass T → Φ (S + T) = Φ S + Φ T
  map_smul : ∀ (c : ℂ) T, IsTraceClass T → Φ (c • T) = c • Φ T
  trace_eq : ∀ T, IsTraceClass T → trace (Φ T) = trace T
  completelyPositive : ∀ (k : ℕ) (X : Matrix (ι × Fin k) (ι × Fin k) ℂ),
    IsTraceClass X → IsPositive X → IsPositive (ampliate k Φ X)

/-- The diamond-norm distance (Eq. (2)) `‖Φ − Ψ‖_⋄ ∈ [0, ∞]`: the supremum over finite references
`ℂ^k` and states `X` on `H_in ⊗ ℂ^k` of `‖((Φ − Ψ) ⊗ I)(X)‖₁`. -/
def dnorm (Φ Ψ : Matrix ι ι ℂ → Matrix κ κ ℂ) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (X : Matrix (ι × Fin k) (ι × Fin k) ℂ) (_ : IsState X),
    traceNorm (ampliate k Φ X - ampliate k Ψ X)

/-- Tensor product `T₁ ⊗ ⋯ ⊗ Tₙ`, an operator on `ℓ²(Fin n → ι)`. -/
def tensorProd {n : ℕ} (T : Fin n → Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  fun x y => ∏ j, T j (x j) (y j)

/-- `P` is the tensor power `Φ^{⊗n}`: a channel with `P(T₁ ⊗ ⋯ ⊗ Tₙ) = Φ(T₁) ⊗ ⋯ ⊗ Φ(Tₙ)` for
trace-class `Tⱼ`. -/
def IsTensorPower (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (n : ℕ)
    (P : Matrix (Fin n → ι) (Fin n → ι) ℂ → Matrix (Fin n → κ) (Fin n → κ) ℂ) : Prop :=
  IsChannel P ∧ ∀ T : Fin n → Matrix ι ι ℂ, (∀ j, IsTraceClass (T j)) →
    P (tensorProd T) = tensorProd (fun j => Φ (T j))

/-- An `(n, K, ε)` classical code for `Φ` (Definition 3): codeword states `ρ_k` on `H_in^{⊗n}` and a
decoding channel `D : H_out^{⊗n} → ℂ^K` with classical (diagonal) outputs, such that
`‖D(Φ^{⊗n}(ρ_k)) − |k⟩⟨k|‖₁ ≤ ε` for every `k`. -/
def IsClassicalCode (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (n K : ℕ) (ε : ℝ) : Prop :=
  ∃ (P : Matrix (Fin n → ι) (Fin n → ι) ℂ → Matrix (Fin n → κ) (Fin n → κ) ℂ)
    (ρ : Fin K → Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (D : Matrix (Fin n → κ) (Fin n → κ) ℂ → Matrix (Fin K) (Fin K) ℂ),
    IsTensorPower Φ n P ∧ (∀ k, IsState (ρ k)) ∧ IsChannel D ∧
    (∀ X, IsTraceClass X → (D X).IsDiag) ∧
    ∀ k, WildeQIT.traceNorm (D (P (ρ k)) - Matrix.single k k 1) ≤ ε

/-- Definition 3: `R` is classically achievable for `Φ`. -/
def IsClassicallyAchievable (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ nε : ℕ, ∀ n ≥ nε, ∃ K : ℕ, 0 < K ∧ (n : ℝ) * R ≤ Real.logb 2 K ∧
    IsClassicalCode Φ n K ε

/-- Definition 3: the classical capacity `C(Φ) ∈ [−∞, ∞]`, the supremum of the classically
achievable rates. -/
def classicalCapacity (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) : EReal :=
  sSup ((fun R : ℝ => (R : EReal)) '' {R : ℝ | IsClassicallyAchievable Φ R})

/-- The operator `V ψ V†` on `ℓ²(ι)` for `V : ℂ^K → ℓ²(ι)` given by its columns. -/
def conjIso {K : ℕ} (V : Matrix ι (Fin K) ℂ) (ψ : Matrix (Fin K) (Fin K) ℂ) : Matrix ι ι ℂ :=
  fun x y => ∑ a, ∑ b, V x a * ψ a b * star (V y b)

/-- An `(n, K, ε)` quantum code for `Φ` (Definition 5): a `K`-dimensional code subspace of
`H_in^{⊗n}`, the range of an isometry `V` (orthonormal columns in `ℓ²`), and a decoding channel
`D : H_out^{⊗n} → ℂ^K`, with `‖D(Φ^{⊗n}(VψV†)) − ψ‖₁ ≤ ε` for every state `ψ` on the code. -/
def IsQuantumCode (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (n K : ℕ) (ε : ℝ) : Prop :=
  ∃ (P : Matrix (Fin n → ι) (Fin n → ι) ℂ → Matrix (Fin n → κ) (Fin n → κ) ℂ)
    (V : Matrix (Fin n → ι) (Fin K) ℂ)
    (D : Matrix (Fin n → κ) (Fin n → κ) ℂ → Matrix (Fin K) (Fin K) ℂ),
    IsTensorPower Φ n P ∧
    (∀ a b : Fin K, ∑' x, star (V x a) * V x b = if a = b then 1 else 0) ∧ IsChannel D ∧
    ∀ ψ : Matrix (Fin K) (Fin K) ℂ, WildeQIT.IsDensityOperator ψ →
      WildeQIT.traceNorm (D (P (conjIso V ψ)) - ψ) ≤ ε

/-- Definition 5: `R` is achievable for quantum communication over `Φ`. -/
def IsQuantumAchievable (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ nε : ℕ, ∀ n ≥ nε, ∃ K : ℕ, 0 < K ∧ (n : ℝ) * R ≤ Real.logb 2 K ∧
    IsQuantumCode Φ n K ε

/-- Definition 5: the quantum capacity `Q(Φ) ∈ [−∞, ∞]`. -/
def quantumCapacity (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) : EReal :=
  sSup ((fun R : ℝ => (R : EReal)) '' {R : ℝ | IsQuantumAchievable Φ R})

end LeungSmithContinuity.InfDim


