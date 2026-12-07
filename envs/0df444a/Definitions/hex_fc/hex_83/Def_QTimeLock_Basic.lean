-- Prove2me | Definitions.hex_fc.hex_83.Def_QTimeLock_Basic
-- name    : QTimeLock_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:00.952501+00:00
-- url     : https://prove2.me/theorems/fc83f262-c977-5874-b92e-671b6022040e
-- title:
--   Vectors, Hadamard encodings $U_x$, binary linear codes and the parameters of Construction 3.1
-- statement:
--   Finite-dimensional preliminaries for the mission. A register with computational basis $\iota$ carries vectors $\iota\to\mathbb C$; $\{0,1\}^W$ is the basis of a register of qubits labelled by $W$. The module fixes the basis vector $|y\rangle$, the Euclidean norm, the inner product $\langle u|v\rangle$, rank-one operators $|u\rangle\langle v|$, density operators, unitaries, POVMs, the probability $\mathrm{Tr}(M\rho)$, tensor products $\bigotimes_i M_i$ over an index set, uniform averages, and the operator norm $\|M\|_\infty$.
--
--   **Definition 2.5.** An $[n,k,d]$-code is a $k$-dimensional subspace $C\subseteq\mathbb F_2^n$ with
--   $$\min_{x,y\in C,\ x\neq y}|x-y|\ \ge\ d,$$
--   where $|x-y|$ is the Hamming distance. An encoder of such a code is an injective linear map $\mathbb F_2^k\to\mathbb F_2^n$ with image $C$; footnote 4's repetition encoder $C_{\lambda,k}(a)=a\|a\|\cdots\|a$ ($\lambda$ copies) is an example of a $[\lambda k,k,\lambda]$-code.
--
--   **Definition 2.6.** For a codeword $x\in\{0,1\}^n$,
--   $$U_x:=\bigotimes_{i=1}^n H^{x_i},$$
--   with $H$ the Hadamard gate.
--
--   **Parameters of Construction 3.1.** $k(T)=2\lfloor\log_2(T+1)\rfloor-2$, $g=\lceil T/2\rceil-1$, $\theta=\pi/(4g+2)$, and
--   $$\beta_{r,p,\varepsilon,N}=\frac1N+2r\sqrt{\frac{1+(p-1)\varepsilon}{N}},$$
--   the right-hand side of Equation (7).
--
--   These objects are shared by every statement of the mission.
--
--   **Formalization Note** $k(T)$ and $g$ are natural numbers; at $T=0$ (where the source's $k=-2$ is undefined) truncated subtraction gives $k(0)=k(1)=0$ and $g(0)=g(1)=0$.
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, pp. 9–12, Definitions 2.5, 2.6, footnote 4, Construction 3.1 step 1 and PSolve step 2, Equation (7)

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace QTimeLock

/-! # Basic objects (Ananth–Lin, arXiv:2609.38894v1, Section 2, pp. 9–11)

Vectors and operators on finite-dimensional spaces `ι → ℂ`, indexed by a finite computational
basis `ι`. Rows of a matrix are outputs, columns inputs. Bit strings are vectors over `ZMod 2`
(addition is XOR). -/

/-- The computational basis of a register whose qubits (wires) are labelled by `W`:
`{0,1}^W`. For `W = Fin n` this is `{0,1}^n`. -/
abbrev Qb (W : Type) := W → ZMod 2

/-- The computational basis vector `|y⟩`. -/
def ket {ι : Type} [DecidableEq ι] (y : ι) : ι → ℂ := fun z => if z = y then 1 else 0

/-- The Euclidean norm `‖v‖ = (∑ᵢ |vᵢ|²)^{1/2}` of a vector. -/
def vnorm {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)

/-- The inner product `⟨u|v⟩ = ∑ᵢ conj(uᵢ) vᵢ` (antilinear in the first slot). -/
def braket {ι : Type} [Fintype ι] (u v : ι → ℂ) : ℂ := star u ⬝ᵥ v

/-- The (unnormalized) rank-one operator `|u⟩⟨v|`. -/
def outer {ι : Type} (u v : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec u (star v)

/-- A unit vector: `⟨v|v⟩ = 1`. -/
def IsUnitVec {ι : Type} [Fintype ι] (v : ι → ℂ) : Prop := braket v v = 1

/-- A density operator: positive semidefinite with unit trace. -/
def IsDensity {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- A unitary matrix. -/
def IsUnitary {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup ι ℂ

/-- A POVM indexed by a finite outcome type: positive semidefinite effects summing to `I`. -/
def IsPOVM {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (M : κ → Matrix ι ι ℂ) : Prop :=
  (∀ o, (M o).PosSemidef) ∧ ∑ o, M o = 1

/-- `Tr(M ρ)` (real part): the probability of the outcome with effect `M` on the state `ρ`. -/
def probOf {ι : Type} [Fintype ι] (M ρ : Matrix ι ι ℂ) : ℝ := (M * ρ).trace.re

/-- The tensor product `⊗_{i} Mᵢ` of operators on registers indexed by `i : κ`, acting on the
joint register with basis `κ → ι` (one `ι`-register per index). -/
def piKron {κ ι : Type} [Fintype κ] (M : κ → Matrix ι ι ℂ) : Matrix (κ → ι) (κ → ι) ℂ :=
  Matrix.of fun y x => ∏ i, M i (y i) (x i)

/-- The tensor product `⊗_{i} vᵢ` of vectors, on the joint register with basis `κ → ι`. -/
def piKet {κ ι : Type} [Fintype κ] (v : κ → ι → ℂ) : (κ → ι) → ℂ := fun x => ∏ i, v i (x i)

/-- The average `𝔼_{a} f(a) = |α|⁻¹ ∑_a f(a)` over the uniform distribution on a finite type
(for `α` empty it is `0`; every use below has `α` nonempty). -/
def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ := (∑ a, f a) / (Fintype.card α : ℝ)

/-- The operator (spectral) norm `‖M‖_∞` of a square matrix: the norm of the induced continuous
linear map on the Euclidean space `ℂ^ι`. -/
def opNorm {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M‖

/-! ## Hadamard-basis encodings (Definitions 2.5, 2.6, p. 10) -/

/-- The single-qubit Hadamard gate `H`, `⟨y|H|x⟩ = (−1)^{xy}/√2`, on the basis `ZMod 2`. -/
def hadamard : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun y x => (if y * x = 1 then -1 else 1) / (Real.sqrt 2 : ℂ)

/-- **Definition 2.6** (p. 10). For a bit string `c ∈ {0,1}^ι`, the unitary
`U_c := ⊗_{i} H^{c_i}`: the Hadamard gate on the coordinates with `c_i = 1`, the identity on the
others. Matrix entry `⟨y|U_c|x⟩ = ∏ᵢ ⟨yᵢ|H^{cᵢ}|xᵢ⟩`. -/
def hadU {ι : Type} [Fintype ι] (c : ι → ZMod 2) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  piKron fun i => if c i = 1 then hadamard else (1 : Matrix (ZMod 2) (ZMod 2) ℂ)

/-- **Definition 2.5** (p. 10). A binary linear `[n, k, d]`-code: a `k`-dimensional subspace `C` of
`𝔽₂ⁿ` whose distinct codewords are at Hamming distance at least `d`. -/
def IsLinearCode {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (k d : ℕ) : Prop :=
  Module.finrank (ZMod 2) C = k ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

/-- An encoder of an `[n, k, d]`-code: an injective linear map `𝔽₂ᵏ → 𝔽₂ⁿ` whose image is an
`[n, k, d]`-code (Construction 3.1, step 1, p. 11: "Let `C_{λ,k}` be an `[n,k,d]`-code"; the
encoding of `a` is `C_{λ,k}(a)`). -/
def IsCodeEncoder {n k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (d : ℕ) : Prop :=
  Function.Injective enc ∧ IsLinearCode (LinearMap.range enc) k d

/-- Footnote 4 (p. 11): the repetition encoder `C_{λ,k}(a) := a‖a‖⋯‖a` (`λ` copies) of
`a ∈ {0,1}^k`; coordinate `j ∈ [λk]`, written `j = (copy, position)`, carries `a_position`. -/
def repEnc (lam k : ℕ) : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) fun j => (finProdFinEquiv.symm j).2

/-! ## Parameters of Construction 3.1 (pp. 11–12) -/

/-- `k(T) := 2⌊log₂(T + 1)⌋ − 2` (Construction 3.1, step 1, p. 11). In `ℕ`; at `T = 0` (where the
source's value `−2` is undefined) truncated subtraction gives `0 = k(1)`. -/
def kOf (T : ℕ) : ℕ := 2 * Nat.log 2 (T + 1) - 2

/-- `g := ⌈T/2⌉ − 1`, the number of Grover iterations of PSolve (step 2, p. 12). `⌈T/2⌉ = ⌊(T+1)/2⌋`;
at `T = 0` truncated subtraction gives `0 = g(1)`. -/
def gOf (T : ℕ) : ℕ := (T + 1) / 2 - 1

/-- `θ := π/(4g + 2)` (PSolve, step 2, p. 12). -/
def thetaOf (T : ℕ) : ℝ := Real.pi / (4 * (gOf T : ℝ) + 2)

/-- `β_{r,p,ε,N} := 1/N + 2r·√((1 + (p − 1)ε)/N)`, the right-hand side of Equation (7) (Lemma 5.4,
p. 19) with `N = 2^k`, as used in Corollary 5.5 and Lemma 5.6 (p. 20). -/
def beta (r p : ℕ) (ε N : ℝ) : ℝ := 1 / N + 2 * r * Real.sqrt ((1 + ((p : ℝ) - 1) * ε) / N)

end QTimeLock


