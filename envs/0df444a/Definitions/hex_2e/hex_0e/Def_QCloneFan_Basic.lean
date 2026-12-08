-- Prove2me | Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic
-- name    : QCloneFan_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:21.690792+00:00
-- url     : https://prove2.me/theorems/2e0e7ad0-0909-5924-b430-25dc29dd692e
-- title:
--   Finite-dimensional substrate: vectors, entropy (ln), mutual information, site reductions, Paulis, CNOT, Bell states, Werner output (57), symmetric states
-- statement:
--   # Finite-dimensional substrate for *Quantum Cloning Machines and the Applications*
--
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu,
--   arXiv:1301.2956v4 (2014), Sections II–VII and IX–X (finite-dimensional systems, p. 6, Eq. (27)).
--
--   Vectors are plain functions `ι → ℂ` on a finite index type (a fixed orthonormal basis);
--   operators are `Matrix ι ι ℂ`. Densities, channels and partial traces are the published
--   `QAlgorithms` layer (`IsDensityMatrix`, `IsChannel` = finite normalized Kraus family,
--   `traceLeft` = trace over the first factor, `traceRight` = trace over the second factor);
--   tensor powers, permutation operators, the symmetric projector `s_M` and `d[N]` are the
--   published `MixedCloning.Optimal` layer.
--
--   * `IsUnitVec`, `braket φ ψ = ⟨φ|ψ⟩`, `ketbra ψ φ = |ψ⟩⟨φ|`, `expect ρ ψ = ⟨ψ|ρ|ψ⟩`, `ket i`.
--   * `entropy` — von Neumann entropy with the natural logarithm, `S(ρ) = −Tr ρ ln ρ` (p. 10);
--     `mutualInfo ρ = S(ρ_a) + S(ρ_b) − S(ρ_ab)`.
--   * `siteReduce i ρ` — the reduced density matrix of site `i` of an operator on `(Fin M → a)`.
--   * `siteOp i A` — `A` on site `i`, identity elsewhere.
--   * qubit Pauli matrices, `blochState r = (I + r·σ)/2`, the qudit shift/clock operators
--     `U_{m,n} = Σ_k ω^{kn}|k+m⟩⟨k|` (Eqs. (89), (215)), the generalized CNOT `|a⟩|b⟩ ↦ |a⟩|b+a⟩`
--     (Eqs. (35), (258)), the Bell vectors `|B_{m,n}⟩ = d^{-1/2} Σ_k ω^{kn}|k⟩|k+m⟩` (Eqs. (90), (214),
--     (266)).
--   * `wernerOut d N k ψ` — Werner's output (57) for `M = N + k`:
--     `(d[N]/d[M]) s_M (|ψ⟩⟨ψ|^{⊗N} ⊗ I^{⊗(M−N)}) s_M`.
--   * `occ`, `symState M v` — the normalized symmetric state `|n⟩` with occupation numbers `v`
--     (Eq. (63)); `dicke M k` — the qubit symmetric state with `k` qubits in `|1⟩`
--     (`|(M−k)↑, k↓⟩`, `|(M−k)0, k1⟩`).
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Secs. II-VII (pp. 6-61), Eqs. (27), (35), (57), (63), (89)-(90), (141), (167), (214)-(215), (258)

import Mathlib
import Definitions.hex_56.hex_dc.Def_NoLocalBroadcast_Broadcast_Model
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap

/-!
# Finite-dimensional substrate for *Quantum Cloning Machines and the Applications*

H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu,
arXiv:1301.2956v4 (2014), Sections II–VII and IX–X (finite-dimensional systems, p. 6, Eq. (27)).

Vectors are plain functions `ι → ℂ` on a finite index type (a fixed orthonormal basis);
operators are `Matrix ι ι ℂ`. Densities, channels and partial traces are the published
`QAlgorithms` layer (`IsDensityMatrix`, `IsChannel` = finite normalized Kraus family,
`traceLeft` = trace over the first factor, `traceRight` = trace over the second factor);
tensor powers, permutation operators, the symmetric projector `s_M` and `d[N]` are the
published `MixedCloning.Optimal` layer.

* `IsUnitVec`, `braket φ ψ = ⟨φ|ψ⟩`, `ketbra ψ φ = |ψ⟩⟨φ|`, `expect ρ ψ = ⟨ψ|ρ|ψ⟩`, `ket i`.
* `entropy` — von Neumann entropy with the natural logarithm, `S(ρ) = −Tr ρ ln ρ` (p. 10);
  `mutualInfo ρ = S(ρ_a) + S(ρ_b) − S(ρ_ab)`.
* `siteReduce i ρ` — the reduced density matrix of site `i` of an operator on `(Fin M → a)`.
* `siteOp i A` — `A` on site `i`, identity elsewhere.
* qubit Pauli matrices, `blochState r = (I + r·σ)/2`, the qudit shift/clock operators
  `U_{m,n} = Σ_k ω^{kn}|k+m⟩⟨k|` (Eqs. (89), (215)), the generalized CNOT `|a⟩|b⟩ ↦ |a⟩|b+a⟩`
  (Eqs. (35), (258)), the Bell vectors `|B_{m,n}⟩ = d^{-1/2} Σ_k ω^{kn}|k⟩|k+m⟩` (Eqs. (90), (214),
  (266)).
* `wernerOut d N k ψ` — Werner's output (57) for `M = N + k`:
  `(d[N]/d[M]) s_M (|ψ⟩⟨ψ|^{⊗N} ⊗ I^{⊗(M−N)}) s_M`.
* `occ`, `symState M v` — the normalized symmetric state `|n⟩` with occupation numbers `v`
  (Eq. (63)); `dicke M k` — the qubit symmetric state with `k` qubits in `|1⟩`
  (`|(M−k)↑, k↓⟩`, `|(M−k)0, k1⟩`).
-/

noncomputable section

namespace QCloneFan

open Matrix
open scoped ComplexConjugate Kronecker

section Vectors

variable {ι κ : Type*}

/-- A unit vector: `Σᵢ |ψᵢ|² = 1`. -/
def IsUnitVec [Fintype ι] (ψ : ι → ℂ) : Prop := ∑ i, ‖ψ i‖ ^ 2 = 1

/-- The inner product `⟨φ|ψ⟩ = Σᵢ φᵢ* ψᵢ` (antilinear in the first argument). -/
def braket [Fintype ι] (φ ψ : ι → ℂ) : ℂ := ∑ i, conj (φ i) * ψ i

/-- The operator `|ψ⟩⟨φ|`. -/
def ketbra (ψ : ι → ℂ) (φ : κ → ℂ) : Matrix ι κ ℂ := Matrix.of fun i j => ψ i * conj (φ j)

/-- The expectation value `⟨ψ|ρ|ψ⟩` (the fidelity of `ρ` with the pure target `ψ`). -/
def expect [Fintype ι] (ρ : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℂ := braket ψ (ρ *ᵥ ψ)

/-- The basis vector `|i⟩`. -/
def ket [DecidableEq ι] (i : ι) : ι → ℂ := fun j => if j = i then 1 else 0

/-- The product vector `|ψ⟩ ⊗ |φ⟩`. -/
def tens (ψ : ι → ℂ) (φ : κ → ℂ) : ι × κ → ℂ := fun p => ψ p.1 * φ p.2

end Vectors

/-- Von Neumann entropy with the natural logarithm, `S(ρ) = −Tr ρ ln ρ = Σ_λ −λ ln λ` over the
eigenvalues of the Hermitian matrix `ρ` (p. 10). (Value `0` on non-Hermitian input, which is never
used: every argument below is a state.) -/
def entropy {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  if h : ρ.IsHermitian then ∑ i, Real.negMulLog (h.eigenvalues i) else 0

/-- Quantum mutual information `I(ρ_ab) = S(ρ_a) + S(ρ_b) − S(ρ_ab)` (natural logarithm, p. 10). -/
def mutualInfo {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  entropy (QAlgorithms.traceRight ρ) + entropy (QAlgorithms.traceLeft ρ) - entropy ρ

section Sites

variable {M : ℕ} {a : Type*} [Fintype a] [DecidableEq a]

/-- The reduced density matrix of site `i` of an operator on `M` sites:
`(ρ_i)_{x y} = Σ_{w, w_i = x} ρ_{w, w[i ↦ y]}` (all other sites traced out). -/
def siteReduce (i : Fin M) (ρ : Matrix (Fin M → a) (Fin M → a) ℂ) : Matrix a a ℂ :=
  Matrix.of fun x y => ∑ w : Fin M → a, if w i = x then ρ w (Function.update w i y) else 0

/-- The operator `A` acting on site `i`, the identity on every other site. -/
def siteOp (i : Fin M) (A : Matrix a a ℂ) : Matrix (Fin M → a) (Fin M → a) ℂ :=
  Matrix.of fun w w' => A (w i) (w' i) * if ∀ t, t ≠ i → w t = w' t then 1 else 0

end Sites

section Qubit

/-- Pauli `σ_x` (`X`). -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli `σ_y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Pauli `σ_z` (`Z`). -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The qubit operator with Bloch vector `r`: `(I + r_x σ_x + r_y σ_y + r_z σ_z)/2`
(a pure state when `|r| = 1`; Eqs. (141)-(142), (152)). -/
def blochState (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (r 0 : ℂ) • pauliX + (r 1 : ℂ) • pauliY + (r 2 : ℂ) • pauliZ)

/-- The equatorial qubit `(|0⟩ + e^{iφ}|1⟩)/√2` (Eq. (167), `|↑⟩ = |0⟩`, `|↓⟩ = |1⟩`). -/
def equator (φ : ℝ) : Fin 2 → ℂ :=
  ![(1 / Real.sqrt 2 : ℂ), Complex.exp (φ * Complex.I) / Real.sqrt 2]

/-- The orthogonal qubit `|ψ⊥⟩ = ψ₁*|0⟩ − ψ₀*|1⟩` (Eqs. (32), (49)). -/
def perpQubit (ψ : Fin 2 → ℂ) : Fin 2 → ℂ := ![conj (ψ 1), -conj (ψ 0)]

end Qubit

section Qudit

variable (d : ℕ)

/-- `ω = e^{2πi/d}`. -/
def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

/-- The generalized Pauli operator `U_{m,n} = Σ_k ω^{kn}|k+m⟩⟨k| = σ_x^m σ_z^n`
(Eqs. (89), (215); `σ_x|k⟩ = |k+1⟩`, `σ_z|k⟩ = ω^k|k⟩`, arithmetic mod `d`). -/
def gpauli (m n : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if i = j + m then omega d ^ ((j : ℕ) * (n : ℕ)) else 0

/-- The generalized CNOT `|a⟩|b⟩ ↦ |a⟩|b + a⟩` (control first; Eq. (35) for `d = 2`, Eq. (258)). -/
def gcnot : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0

/-- The Bell vector `|B_{m,n}⟩ = d^{-1/2} Σ_k ω^{kn}|k⟩|k+m⟩` (Eqs. (90), (214), (266));
`bell d 0 0` is `|Φ⁺⟩ = d^{-1/2} Σ_k |kk⟩`. -/
def bell (m n : Fin d) : Fin d × Fin d → ℂ :=
  fun p => if p.2 = p.1 + m then omega d ^ ((p.1 : ℕ) * (n : ℕ)) / Real.sqrt d else 0

/-- `CNOT₁₃ ⊗ CNOT₂₄` on four qudits in the layout `((1, 2), (3, 4))` (Alice holds `1, 3`, Bob holds
`2, 4`): `|a₁ b₂ a₃ b₄⟩ ↦ |a₁ b₂ (a₃ + a₁) (b₄ + b₂)⟩` (Secs. VI.A-VI.B, Eqs. (258), (260)-(261)). -/
def localCnot : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2.1 = q.2.1 + q.1.1 ∧ p.2.2 = q.2.2 + q.1.2 then 1 else 0

/-- `V_A ⊗ V_B` on four qudits in the layout `((1, 2), (3, 4))`, `V_A` acting on Alice's qudits
`(1, 3)` and `V_B` on Bob's qudits `(2, 4)`. -/
def localApply (VA VB : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (v : (Fin d × Fin d) × (Fin d × Fin d) → ℂ) : (Fin d × Fin d) × (Fin d × Fin d) → ℂ :=
  fun p => ∑ q, VA (p.1.1, p.2.1) (q.1.1, q.2.1) * VB (p.1.2, p.2.2) (q.1.2, q.2.2) * v q

end Qudit

section Symmetric

open MixedCloning.Optimal

/-- Werner's `N → M` cloner output (57), `M = N + k`:
`ρ_out = (d[N]/d[M]) s_M (|ψ⟩⟨ψ|^{⊗N} ⊗ I^{⊗(M−N)}) s_M`, `d[N] = C(d+N−1, N)`. -/
def wernerOut (d N k : ℕ) (ψ : Fin d → ℂ) : Matrix (Word (Fin d) (N + k)) (Word (Fin d) (N + k)) ℂ :=
  ((symDimension d N : ℂ) / symDimension d (N + k)) •
    (symProjector (Fin d) (N + k) * appendIdentity N k (tensorPower N (pure ψ)) *
      symProjector (Fin d) (N + k))

/-- Occupation numbers of a word: `occ w i = #{t | w t = i}`. -/
def occ {M d : ℕ} (w : Fin M → Fin d) : Fin d → ℕ :=
  fun i => (Finset.univ.filter fun t => w t = i).card

/-- The normalized completely symmetric state `|v⟩ = |v₀, …, v_{d−1}⟩` of `M` qudits with `vᵢ`
qudits in `|i⟩` (Eq. (63)): amplitude `(M!/∏ vᵢ!)^{-1/2}` on every word with these occupation
numbers (the zero vector when `Σ vᵢ ≠ M`). -/
def symState {d : ℕ} (M : ℕ) (v : Fin d → ℕ) : (Fin M → Fin d) → ℂ :=
  fun w => if occ w = v then ((Real.sqrt (Nat.multinomial Finset.univ v))⁻¹ : ℝ) else 0

/-- The qubit symmetric (Dicke) state `|(M−k)0, k1⟩ = |(M−k)↑, k↓⟩`: amplitude `C(M,k)^{-1/2}` on
every word with exactly `k` entries `1`. -/
def dicke (M k : ℕ) : (Fin M → Fin 2) → ℂ :=
  fun w => if (Finset.univ.filter fun t => w t = 1).card = k then
    ((Real.sqrt (Nat.choose M k))⁻¹ : ℝ) else 0

end Symmetric

end QCloneFan


