-- Prove2me | Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
-- name    : WangWildeExactCost_Kernels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:48.283596+00:00
-- url     : https://prove2.me/theorems/c88eb115-8a67-5f40-a0be-7650ed78fbf7
-- title:
--   Kernels on $\ell^2(I)$, partial transpose $T_B$, completely-PPT-preserving channels, Choi kernel $J^N$, $\Phi^d$ and tensor products
-- statement:
--   A separable Hilbert space is $\ell^2(I)$ with a countable index type $I$; an operator is its kernel $X_{ij}=\langle i|X|j\rangle$. A bipartite kernel on $\alpha\times\beta$ has Alice's system $\alpha$ and Bob's system $\beta$.
--
--   * $X\ge0$ (`IsPSD`): every finite compression of $X$ is positive semidefinite; $X\le Y$ (`KLE`) means $Y-X\ge0$.
--   * $X^{T_B}$ (`ptB`): $\langle ab|X^{T_B}|a'b'\rangle=\langle ab'|X|a'b\rangle$, the partial transpose on Bob's factor in the fixed basis.
--   * `ampL N X` $=(\mathrm{id}_C\otimes N)(X)$, `ampR N X` $=(N\otimes\mathrm{id}_C)(X)$, applied slice-wise.
--   * `IsCPMap Φ`: for every $k$, $\mathrm{id}_k\otimes\Phi$ maps positive finitely supported kernels to positive kernels.
--   * `IsCPPTChannel P` (Sec. II.A, p. 3): $P_{AB\to A'B'}$ is a quantum channel and $T_{B'}\circ P\circ T_B$ is completely positive.
--   * `IsPPT ρ`: $\rho^{T_B}\ge0$.
--   * `choi N` $=J^N_{RB}=\sum_{i,j}|i\rangle\langle j|_R\otimes N(|i\rangle\langle j|_A)$ (Eq. (43)), $R\cong A$ on Alice's side.
--   * `maxEnt d` $=\Phi^d=\frac1d\sum_{i,j}|ii\rangle\langle jj|$ (p. 5).
--   * `bipTensor`, `bipPow`: $X\otimes Y$ and $X^{\otimes n}$ of bipartite kernels with Alice's factors grouped; `choiPow N n` $=(J^N)^{\otimes n}$, the Choi kernel of $N^{\otimes n}$.
--   * `chanTensor N M` $=N\otimes M$; `applyMid N ρ` $=N_{A\to B}(\rho_{A'AB'})$; `tensorIn ρ X` $=\rho_A\otimes X$; `inputOp i j X` $=|i\rangle\langle j|_A\otimes X$; `sliceB Y k l` contracts Bob's output with $\langle k|\cdot|l\rangle$.
--   * `log2E` ($\log_2$ on $[0,\infty]$, $\log_2 0=-\infty$) and `exp2E` ($2^x$ on $[-\infty,\infty]$).
--
--   **Formalization Note** Complete positivity of $T_{B'}\circ P\circ T_B$ is tested on finitely supported inputs, where the composite is defined (in infinite dimension the partial transpose of a trace-class operator need not be trace class); in finite dimension this is ordinary complete positivity. States and channels are the published `Dependency50.P33` objects.
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Sec. II.A p. 3, Eqs. (43)-(44) p. 7, Eqs. (115)-(116) p. 12

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33

/-!
# Operators on separable Hilbert spaces as kernels; partial transposes; completely-PPT-preserving channels

X. Wang and M. M. Wilde, *Exact entanglement cost of quantum states and channels under
PPT-preserving operations*, arXiv:1809.09592v2, Sec. II.A (p. 3), Sec. III (p. 7, Eqs. (43)-(44)),
Sec. IV.A (pp. 11-12, Eqs. (115)-(118)).

A separable Hilbert space is `ℓ²(I)` with a countable index type `I` (finite or infinite); an
operator is its kernel `X i j = ⟨i|X|j⟩ : Matrix I I ℂ` in the fixed orthonormal basis. States and
channels are the published ones of `QAlgorithms.Papers.Independent.Dependency50.P33`:
`IsDensity` (positive trace-class kernel of trace one) and `IsTraceClassChannel` (complex-linear,
completely positive, trace-preserving map on trace-class kernels). A bipartite kernel is indexed
by `α × β`: `α` is Alice's system, `β` Bob's. All partial transposes are taken in the fixed basis
on Bob's factor (the paper's `T_B`).

* `IsPSD X` — every finite compression of `X` is positive semidefinite; `KLE X Y` — `X ≤ Y`,
  i.e. `Y − X` is positive (operator inequalities between possibly unbounded kernels are read
  compression-wise; in finite dimension this is the Loewner order).
* `ptB X` — partial transpose on Bob's factor.
* `ampL N X` — `(id_C ⊗ N)(X)` for an ancilla `C` on the left, `ampR N X` — `(N ⊗ id_C)(X)`.
* `IsCPMap Φ` — complete positivity on finitely supported inputs (all finite ancillas).
* `IsCPPTChannel P` — `P` is a channel and `T_{B'} ∘ P ∘ T_B` is completely positive (p. 3).
* `choi N` — the Choi kernel `J^N = Σ_{i,j} |i⟩⟨j|_R ⊗ N(|i⟩⟨j|_A)` (Eq. (43)), `R ≅ A` on Alice's
  side; `maxEnt d` — `Φ^d = (1/d) Σ |ii⟩⟨jj|` (p. 5).
* `bipTensor`, `bipPow` — tensor products of bipartite kernels with Alice's factors grouped.
* `chanTensor N M` — the tensor-product channel `N ⊗ M` (Alice holds `A A'`, Bob `B B'`).
* `applyMid N ρ` — `N_{A→B}(ρ_{A'AB'})` for a state of Alice's `A' A` and Bob's `B'`.
-/

noncomputable section

open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

attribute [local instance] Classical.propDecidable

/-- Kernel `X i j = ⟨i|X|j⟩` of an operator on `ℓ²(I)`. -/
abbrev Op (I : Type) := Matrix I I ℂ

/-- Positive (semidefinite) kernel: every finite quadratic form `Σ_{i,j∈s} z̄ᵢ Xᵢⱼ zⱼ` is a
nonnegative real number. -/
def IsPSD {I : Type} (X : Op I) : Prop :=
  ∀ (s : Finset I) (z : I → ℂ),
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re

/-- Operator inequality `X ≤ Y` (compression-wise): `Y − X` is positive. -/
def KLE {I : Type} (X Y : Op I) : Prop := IsPSD (Y - X)

/-- The identity operator `1_I`. -/
def idOp (I : Type) : Op I := fun i j => if i = j then 1 else 0

/-- The matrix unit `|i⟩⟨j|`. -/
def ketBra {I : Type} (i j : I) : Op I := fun k l => if k = i ∧ l = j then 1 else 0

/-- Trace `Tr X = Σᵢ Xᵢᵢ` (used on trace-class kernels). -/
def opTrace {I : Type} (X : Op I) : ℂ := ∑' i, X i i

/-- Trace of a positive kernel in `[0, ∞]`: `Σᵢ Re Xᵢᵢ` (each term `≥ 0` for positive `X`). -/
def traceE {I : Type} (X : Op I) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (X i i).re

/-- Trace pairing `Tr XY = Σᵢ Σⱼ Xᵢⱼ Yⱼᵢ`. -/
def traceProd {I : Type} (X Y : Op I) : ℂ := ∑' i, ∑' j, X i j * Y j i

/-- `X` is the kernel of a bounded self-adjoint operator: `−C·1 ≤ X ≤ C·1` for some `C`. -/
def IsBoundedHerm {I : Type} (X : Op I) : Prop :=
  ∃ C : ℝ, KLE (-((C : ℂ) • idOp I)) X ∧ KLE X ((C : ℂ) • idOp I)

/-- Partial transpose on Bob's factor: `⟨a b|X^{T_B}|a' b'⟩ = ⟨a b'|X|a' b⟩`. -/
def ptB {α β : Type} (X : Op (α × β)) : Op (α × β) := fun p q => X (p.1, q.2) (q.1, p.2)

/-- `(id_C ⊗ N)(X)`: the map `N` applied to the right factor, ancilla `C` on the left. -/
def ampL {C I J : Type} (N : Op I → Op J) (X : Op (C × I)) : Op (C × J) :=
  fun p q => N (fun i j => X (p.1, i) (q.1, j)) p.2 q.2

/-- `(N ⊗ id_C)(X)`: the map `N` applied to the left factor, ancilla `C` on the right. -/
def ampR {C I J : Type} (N : Op I → Op J) (X : Op (I × C)) : Op (J × C) :=
  fun p q => N (fun i j => X (i, p.2) (j, q.2)) p.1 q.1

/-- `X` has finite support: all its nonzero entries lie in `s × s` for a finite `s`. -/
def FinSupp {I : Type} (X : Op I) : Prop :=
  ∃ s : Finset I, ∀ i j, X i j ≠ 0 → i ∈ s ∧ j ∈ s

/-- Complete positivity of a linear map on kernels: for every finite ancilla `ℂ^k`, `id_k ⊗ Φ`
maps positive finitely supported kernels to positive kernels. -/
def IsCPMap {I J : Type} (Φ : Op I → Op J) : Prop :=
  ∀ (k : ℕ) (X : Op (Fin k × I)), FinSupp X → IsPSD X → IsPSD (ampL Φ X)

/-- **Completely-PPT-preserving channel** `P_{AB→A'B'}` (Sec. II.A, p. 3): `P` is a quantum
channel and `T_{B'} ∘ P ∘ T_B` is completely positive. Input: Alice `α`, Bob `β`; output: Alice
`α'`, Bob `β'`. -/
def IsCPPTChannel {α β α' β' : Type} (P : Op (α × β) → Op (α' × β')) : Prop :=
  IsTraceClassChannel P ∧ IsCPMap (fun X => ptB (P (ptB X)))

/-- `ρ` is a PPT state: `ρ^{T_B} ≥ 0`. -/
def IsPPT {α β : Type} (ρ : Op (α × β)) : Prop := IsPSD (ptB ρ)

/-- Choi kernel `J^N_{RB} = N_{A→B}(Γ_{RA}) = Σ_{i,j} |i⟩⟨j|_R ⊗ N(|i⟩⟨j|_A)` (Eq. (43)), with
`R ≅ A` (Alice) and `B` (Bob): `⟨i k|J^N|j l⟩ = ⟨k|N(|i⟩⟨j|)|l⟩`. -/
def choi {A B : Type} (N : Op A → Op B) : Op (A × B) := fun p q => N (ketBra p.1 q.1) p.2 q.2

/-- Maximally entangled state `Φ^d = (1/d) Σ_{i,j} |ii⟩⟨jj|` of Schmidt rank `d` (p. 5), Alice's
factor first. -/
def maxEnt (d : ℕ) : Op (Fin d × Fin d) :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then ((d : ℂ))⁻¹ else 0

/-- Tensor product `X_{αβ} ⊗ Y_{α'β'}` of bipartite kernels, regrouped as `(α α') | (β β')`. -/
def bipTensor {α β α' β' : Type} (X : Op (α × β)) (Y : Op (α' × β')) :
    Op ((α × α') × (β × β')) :=
  fun p q => X (p.1.1, p.2.1) (q.1.1, q.2.1) * Y (p.1.2, p.2.2) (q.1.2, q.2.2)

/-- `n`-fold tensor power `X^{⊗n}` of a bipartite kernel, regrouped as `(α^n) | (β^n)`. -/
def bipPow {α β : Type} (X : Op (α × β)) (n : ℕ) : Op ((Fin n → α) × (Fin n → β)) :=
  fun p q => ∏ r, X (p.1 r, p.2 r) (q.1 r, q.2 r)

/-- The Choi kernel of `N^{⊗n}`: `J^{N^{⊗n}} = (J^N)^{⊗n}` regrouped as `(R^n A^n) | B^n`
(Eqs. (115)-(116): a channel is determined by its values on matrix units). -/
def choiPow {A B : Type} (N : Op A → Op B) (n : ℕ) : Op ((Fin n → A) × (Fin n → B)) :=
  bipPow (choi N) n

/-- Tensor-product channel `N_{A→B} ⊗ M_{A'→B'}`, acting on `A A'` (Alice) and giving `B B'`
(Bob): `(N ⊗ id)(id ⊗ M)`. -/
def chanTensor {A B A' B' : Type} (N : Op A → Op B) (M : Op A' → Op B') :
    Op (A × A') → Op (B × B') :=
  fun X => ampR N (ampL M X)

/-- `N_{A→B}(ρ_{A'AB'})` for `ρ` on Alice's `A' A` and Bob's `B'`; the output is regrouped as
Alice `A'` | Bob `B B'`. -/
def applyMid {A' A B B' : Type} (N : Op A → Op B) (ρ : Op ((A' × A) × B')) :
    Op (A' × (B × B')) :=
  fun p q => N (fun a a₂ => ρ ((p.1, a), p.2.2) ((q.1, a₂), q.2.2)) p.2.1 q.2.1

/-- `ρ_A ⊗ X_{αβ}` regrouped as Alice `A α` | Bob `β`. -/
def tensorIn {A α β : Type} (ρ : Op A) (X : Op (α × β)) : Op ((A × α) × β) :=
  fun p q => ρ p.1.1 q.1.1 * X (p.1.2, p.2) (q.1.2, q.2)

/-- `|i⟩⟨j|_A ⊗ X_{αβ}`, regrouped as Alice `A α` | Bob `β`. -/
def inputOp {A α β : Type} (i j : A) (X : Op (α × β)) : Op ((A × α) × β) :=
  tensorIn (ketBra i j) X

/-- Contraction `⟨k|_B (·) |l⟩_B` of the middle (Bob's output) factor of a kernel on
`α × (B × β)`. -/
def sliceB {α B β : Type} (Y : Op (α × (B × β))) (k l : B) : Op (α × β) :=
  fun p q => Y (p.1, (k, p.2)) (q.1, (l, q.2))

/-- `log₂ x ∈ [−∞, ∞]` of `x ∈ [0, ∞]` (`log₂ 0 = −∞`, `log₂ ∞ = ∞`). -/
def log2E (x : ℝ≥0∞) : EReal := ENNReal.log x * ((Real.log 2)⁻¹ : ℝ)

/-- `2^x ∈ [0, ∞]` of `x ∈ [−∞, ∞]` (`2^{−∞} = 0`, `2^{∞} = ∞`). -/
def exp2E (x : EReal) : ℝ≥0∞ := EReal.exp (x * (Real.log 2 : ℝ))

example {α β : Type} (X : Op (α × β)) : ptB (ptB X) = X := by
  funext p q; rfl

example (d : ℕ) (i j : Fin d) : maxEnt d (i, i) (j, j) = ((d : ℂ))⁻¹ := by
  simp [maxEnt]

end WangWildeExactCost


