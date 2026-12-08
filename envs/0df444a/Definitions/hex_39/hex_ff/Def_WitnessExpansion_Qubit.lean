-- Prove2me | Definitions.hex_39.hex_ff.Def_WitnessExpansion_Qubit
-- name    : WitnessExpansion_Qubit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:47:05.5556+00:00
-- url     : https://prove2.me/theorems/39ff1fe7-4a87-5306-8c10-9bd29acc5a32
-- title:
--   Qubit stabilizer theory and fourth-order Clifford commutant data ($\mathrm{Cl}_n$, $\mathrm{STAB}_n$, $Q$, $P_\lambda$, $D^\pm_\lambda$, $\hat p_\lambda$, $\hat q_\lambda$, $P_2$, triangle witness)
-- statement:
--   $n$ qubits, basis $\{0,1\}^n$ (published `FermiCap.Gaussian.Qubits`), $d=2^n$.
--
--   * `pauliOp a` $\in\mathcal P_n=\{I,X,Y,Z\}^{\otimes n}$ (53); `pauliGroupSet n` $=\{i^cP\}$ (54); `clifford n` $=\mathrm{Cl}_n$, the normalizer of the Pauli group in $U(d)$ (55); `stabPure n` $=\Sigma_n$ (56); `stab n` $=\mathrm{STAB}_n=\mathrm{Conv}(\Sigma_n)$ (57).
--   * `pauliQ n` $=Q=d^{-2}\sum_{P\in\mathcal P_n}P^{\otimes4}$ (61)/(E9).
--   * `Part4`: the partitions of 4; `rep μ` a permutation of cycle type $\mu$; `cycleClass ω`; `classSize` $=m_\mu$ (E4); `chi` $=\chi_\lambda(\mu)$ (Table II); `spechtDim` $=d_\lambda$, `dPlus d`, `dMinus d` $=D^\pm_\lambda$ (Table I); `len` $=\ell(\lambda)$.
--   * `pMom μ A` $=p_\mu(A)=\mathrm{Tr}(P^{(4)}_\pi A^{\otimes4})$ (E5); `qMom μ A` $=q_\mu(A)=\mathrm{Tr}(P^{(4)}_\pi QA^{\otimes4})$ (60)/(E10).
--   * `youngProj λ` $=P_\lambda=(d_\lambda/24)\sum_{\omega\in S_4}\chi_\lambda(\omega)P^{(4)}_\omega$ (E14).
--   * `pHat λ A` $=\hat p_\lambda(A)=\frac1{24}\sum_\mu m_\mu\chi_\lambda(\mu)p_\mu(A)$, `qHat λ A` $=\hat q_\lambda(A)$ likewise (E16).
--   * `pauliFourth ψ` $=P_2(\psi)=d^{-1}\sum_{P\in\mathcal P_n}|\langle\psi|P|\psi\rangle|^4$ (63).
--   * `triangleOp n` $=T=\frac{I+X-Y+Z}{1+\sqrt3}\otimes|0^{n-1}\rangle\langle0^{n-1}|$ and `triangleStd n` $=\tilde T=I-T$ (62)/(E52), for $n\ge1$.
--
--   **Formalization Note.** $\hat p_\lambda,\hat q_\lambda$ are defined by the character sums of (E16); the paper's equal expressions $d_\lambda^{-1}\mathrm{Tr}(P_\lambda A^{\otimes4})$ are not used as definitions. `triangleOp 0` is set to $0$ and never used.
-- source:
--   arXiv:2606.27105v1, Section VI, Eqs. (53)-(63), pp. 10-11; Appendix E, Eqs. (E1)-(E18), (E52), (E114), Tables I-II, pp. 37-48

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana

set_option autoImplicit false

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

/-!
# Qubit magic and the fourth-order Clifford commutant (Section VI and Appendix E)

arXiv:2606.27105v1, Section VI, Eqs. (53)-(63), (66), pp. 10-11; Appendix E, Eqs. (E1)-(E18),
Tables I-II, pp. 37-40; Eqs. (E52), (E114), pp. 43, 48.

`n` qubits with computational basis `Fin n → Fin 2` (published `FermiCap.Gaussian.Qubits`), qubit `0`
the first tensor factor; `d = 2^n`. The Pauli matrices and Pauli strings are the published
`FermiCap.Gaussian.pauliX/Y/Z` and `pauliString` (`X = [[0,1],[1,0]]`, `Y = [[0,−i],[i,0]]`,
`Z = diag(1,−1)`).

* `pauliOp a` is the phase-free Pauli string `P ∈ P_n = {I,X,Y,Z}^{⊗n}` (53) with letters
  `a : Fin n → Fin 4` (`0 ↦ I, 1 ↦ X, 2 ↦ Y, 3 ↦ Z`).
* `pauliGroupSet n` is the Pauli group `{i^a P}` (54); `clifford n` is `Cl_n`, its normalizer in
  `U(d)` (55); `stabPure n` is `Σ_n` (56) and `stab n` is `STAB_n = Conv(Σ_n)` (57).
* `pauliQ n = Q = d⁻² Σ_{P∈P_n} P^{⊗4}` (61)/(E9) on `(ℂ^d)^{⊗4}`.
* `Part4` indexes the partitions of `4` (cycle types of `S_4`); `rep μ` is a permutation of cycle
  type `μ`; `cycleClass ω` the cycle type of `ω`; `classSize` is `m_μ` (E4); `chi` is Table II;
  `spechtDim` is `d_λ`; `dPlus`, `dMinus` are `D^±_λ` of Table I; `len` is the length `ℓ(λ)`.
* `pMom μ A = Tr(P^{(4)}_π A^{⊗4})` (E5) and `qMom μ A = Tr(P^{(4)}_π Q A^{⊗4})` (60)/(E10), `π` of
  cycle type `μ` (the value does not depend on the representative).
* `youngProj λ = P_λ = (d_λ/24) Σ_{ω∈S_4} χ_λ(ω) P^{(4)}_ω` (E14).
* `pHat λ A = (1/24) Σ_μ m_μ χ_λ(μ) p_μ(A)` and `qHat λ A = (1/24) Σ_μ m_μ χ_λ(μ) q_μ(A)` (E16).
* `pauliFourth ψ = P_2(ψ) = d⁻¹ Σ_{P∈P_n} |⟨ψ|P|ψ⟩|^4` (63)/(E114).
* `triangleOp n = T = (I + X − Y + Z)/(1+√3) ⊗ |0^{n−1}⟩⟨0^{n−1}|` and `triangleStd n = T̃ = I − T`
  (62)/(E52) (for `n ≥ 1`; the operator is set to `0` at `n = 0`, which is never used).
-/

namespace WitnessExpansion

open FermiCap.Gaussian

/-- The one-qubit Paulis `I, X, Y, Z` indexed by `Fin 4`. -/
def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![1, pauliX, pauliY, pauliZ]

/-- The phase-free Pauli string `P_a = ⊗_k σ_{a_k}` (Eq. (53)). -/
def pauliOp {n : ℕ} (a : Fin n → Fin 4) : Op n := pauliString (fun k => pauli1 (a k))

/-- The `n`-qubit Pauli group `{i^c P | c ∈ {0,1,2,3}, P ∈ P_n}` (Eq. (54)), as unitaries. -/
def pauliGroupSet (n : ℕ) : Set (unitaryGroup (Qubits n) ℂ) :=
  {U | ∃ (c : Fin 4) (a : Fin n → Fin 4), (U : Op n) = (Complex.I ^ (c : ℕ)) • pauliOp a}

/-- The `n`-qubit Clifford group `Cl_n = {U ∈ U(d) | U P_n U† = P_n}` (Eq. (55)/(E2)). -/
def clifford (n : ℕ) : Subgroup (unitaryGroup (Qubits n) ℂ) :=
  Subgroup.normalizer (pauliGroupSet n)

/-- `|0^n⟩`. -/
def zeroKetQ (n : ℕ) : Qubits n → ℂ := fun x => if x = 0 then 1 else 0

/-- The pure stabilizer states `Σ_n = {U|0^n⟩⟨0^n|U† | U ∈ Cl_n}` (Eq. (56)). -/
def stabPure (n : ℕ) : Set (Op n) :=
  {ρ | ∃ U ∈ clifford n, ρ = (U : Op n) * proj (zeroKetQ n) * star (U : Op n)}

/-- The stabilizer polytope `STAB_n = Conv(Σ_n)` (Eq. (57)). -/
def stab (n : ℕ) : Set (Op n) := convexHull ℝ (stabPure n)

/-- `Q = d⁻² Σ_{P∈P_n} P^{⊗4}` (Eq. (61)/(E9)). -/
def pauliQ (n : ℕ) : Matrix (Fin 4 → Qubits n) (Fin 4 → Qubits n) ℂ :=
  ((Fintype.card (Qubits n) : ℂ) ^ 2)⁻¹ • ∑ a : Fin n → Fin 4, tensorPow (pauliOp a) 4

/-- The partitions of `4` (cycle types of `S_4`, Eq. (E3)). -/
inductive Part4
  | p4 | p31 | p22 | p211 | p1111
  deriving DecidableEq

namespace Part4

instance : Fintype Part4 :=
  ⟨{p4, p31, p22, p211, p1111}, by intro x; cases x <;> simp⟩

/-- A permutation of the given cycle type: `[4]` a 4-cycle, `[3,1]` a 3-cycle, `[2,2]` a double
transposition, `[2,1,1]` a transposition, `[1,1,1,1]` the identity. -/
def rep : Part4 → Equiv.Perm (Fin 4)
  | p4 => finRotate 4
  | p31 => Equiv.swap 0 1 * Equiv.swap 1 2
  | p22 => Equiv.swap 0 1 * Equiv.swap 2 3
  | p211 => Equiv.swap 0 1
  | p1111 => 1

/-- The cycle type of `ω ∈ S_4`. -/
def cycleClass (ω : Equiv.Perm (Fin 4)) : Part4 :=
  if ω.cycleType = {4} then p4
  else if ω.cycleType = {3} then p31
  else if ω.cycleType = {2, 2} then p22
  else if ω.cycleType = {2} then p211
  else p1111

/-- The class sizes `m_μ` (Eq. (E4)). -/
def classSize : Part4 → ℕ
  | p1111 => 1 | p211 => 6 | p22 => 3 | p31 => 8 | p4 => 6

/-- The length `ℓ(λ)` (number of parts). -/
def len : Part4 → ℕ
  | p4 => 1 | p31 => 2 | p22 => 2 | p211 => 3 | p1111 => 4

/-- The dimension `d_λ` of the Specht module (Table I). -/
def spechtDim : Part4 → ℕ
  | p4 => 1 | p31 => 3 | p22 => 2 | p211 => 3 | p1111 => 1

/-- The character table of `S_4` (Table II): `chi λ μ = χ_λ(μ)`. -/
def chi : Part4 → Part4 → ℤ
  | p4, _ => 1
  | p31, p1111 => 3 | p31, p211 => 1 | p31, p22 => -1 | p31, p31 => 0 | p31, p4 => -1
  | p22, p1111 => 2 | p22, p211 => 0 | p22, p22 => 2 | p22, p31 => -1 | p22, p4 => 0
  | p211, p1111 => 3 | p211, p211 => -1 | p211, p22 => -1 | p211, p31 => 0 | p211, p4 => 1
  | p1111, p1111 => 1 | p1111, p211 => -1 | p1111, p22 => 1 | p1111, p31 => 1 | p1111, p4 => -1

/-- `D^+_λ` of Table I as a function of the dimension `d`. -/
def dPlus (d : ℂ) : Part4 → ℂ
  | p4 => (d + 1) * (d + 2) / 6
  | p31 => 0
  | p22 => (d ^ 2 - 1) / 3
  | p211 => 0
  | p1111 => (d - 1) * (d - 2) / 6

/-- `D^-_λ` of Table I as a function of the dimension `d`. -/
def dMinus (d : ℂ) : Part4 → ℂ
  | p4 => (d - 1) * (d + 1) * (d + 2) * (d + 4) / 24
  | p31 => d * (d + 2) * (d ^ 2 - 1) / 8
  | p22 => (d ^ 2 - 4) * (d ^ 2 - 1) / 12
  | p211 => d * (d - 2) * (d ^ 2 - 1) / 8
  | p1111 => (d + 1) * (d - 1) * (d - 2) * (d - 4) / 24

end Part4

open Part4

variable {D : Type} [Fintype D] [DecidableEq D]

/-- `p_μ(A) = Tr(P^{(4)}_π A^{⊗4})`, `π` of cycle type `μ` (Eq. (E5)). -/
def pMom (μ : Part4) (A : Matrix D D ℂ) : ℂ := (permOp (rep μ) * tensorPow A 4).trace

/-- `q_μ(A) = Tr(P^{(4)}_π Q A^{⊗4})`, `π` of cycle type `μ` (Eq. (60)/(E10)). -/
def qMom {n : ℕ} (μ : Part4) (A : Op n) : ℂ :=
  (permOp (rep μ) * pauliQ n * tensorPow A 4).trace

/-- The isotypic projector `P_λ = (d_λ/24) Σ_{ω∈S_4} χ_λ(ω) P^{(4)}_ω` (Eq. (E14)). -/
def youngProj (lam : Part4) : Matrix (Fin 4 → D) (Fin 4 → D) ℂ :=
  ((spechtDim lam : ℂ) / 24) • ∑ ω : Equiv.Perm (Fin 4), ((chi lam (cycleClass ω) : ℤ) : ℂ) • permOp ω

/-- The character transform `p̂_λ(A) = (1/24) Σ_μ m_μ χ_λ(μ) p_μ(A)` (Eq. (E16)). -/
def pHat (lam : Part4) (A : Matrix D D ℂ) : ℂ :=
  (1 / 24 : ℂ) * ∑ μ : Part4, (classSize μ : ℂ) * ((chi lam μ : ℤ) : ℂ) * pMom μ A

/-- The character transform `q̂_λ(A) = (1/24) Σ_μ m_μ χ_λ(μ) q_μ(A)` (Eq. (E16)). -/
def qHat {n : ℕ} (lam : Part4) (A : Op n) : ℂ :=
  (1 / 24 : ℂ) * ∑ μ : Part4, (classSize μ : ℂ) * ((chi lam μ : ℤ) : ℂ) * qMom μ A

/-- The Pauli fourth moment `P_2(ψ) = d⁻¹ Σ_{P∈P_n} |⟨ψ|P|ψ⟩|^4` (Eq. (63)/(E114)). -/
def pauliFourth {n : ℕ} (ψ : Qubits n → ℂ) : ℝ :=
  ((Fintype.card (Qubits n) : ℝ)⁻¹) * ∑ a : Fin n → Fin 4, ‖expect (pauliOp a) ψ‖ ^ 4

/-- The one-qubit triangle block `A = (I + X − Y + Z)/(1+√3)` (Eq. (E59)). -/
def triangleBlock : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 + Real.sqrt 3 : ℝ) : ℂ)⁻¹ • (1 + pauliX - pauliY + pauliZ)

/-- The triangle witness `T = A ⊗ |0^{n−1}⟩⟨0^{n−1}|` on qubit `0` and the last `n−1` qubits
(Eq. (62)/(E52)); defined for `n ≥ 1` (the value `0` at `n = 0` is never used). -/
def triangleOp (n : ℕ) : Op n :=
  fun x y => if h : 0 < n then
    triangleBlock (x ⟨0, h⟩) (y ⟨0, h⟩) *
      (if ∀ k : Fin n, k.val ≠ 0 → x k = 0 ∧ y k = 0 then 1 else 0)
    else 0

/-- The standard triangle witness `T̃ = I − T` (Eq. (62)/(E52)). -/
def triangleStd (n : ℕ) : Op n := 1 - triangleOp n

end WitnessExpansion


