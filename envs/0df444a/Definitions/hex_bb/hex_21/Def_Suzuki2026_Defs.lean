-- Prove2me | Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
-- name    : Suzuki2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T01:19:27.043478+00:00
-- url     : https://prove2.me/theorems/bb21ff8e-9398-5417-999d-36f33d542da6
-- title:
--   QRAC strategies, the canonical Clifford code, the $(n,n-2)$ construction and strategy equivalence
-- statement:
--   Bit strings $x\in\{0,1\}^n$ as `Fin n → Bool`; $\chi_i(x)=(-1)^{x_i}$; edge signs $\eta_i(x)=(-1)^{x_1+\dots+x_{i-1}}$; Clifford generators $T_i|x\rangle=\eta_i(x)|x\oplus e_i\rangle$; $D_i=\operatorname{diag}(\chi_i)$; parity $C$; $J=n^{-1/2}\sum_iT_i$; $P_0=(I+J)/2$; $\beta_\star=\sqrt{1-1/n}$; canonical states $\rho^{\rm can}_x=2P_0|x\rangle\langle x|P_0$, vectors $\psi^{\rm can}_x=\sqrt2P_0|x\rangle$ and observables $O_i^{\rm can}=\beta_\star^{-1}P_0D_iP_0$. Strategies on $\mathbb C^k$: density matrices, bit observables ($-I\preceq O\preceq I$), average bias $\bar b=(nN)^{-1}\sum_{i,x}\chi_i(x)\operatorname{Re}\operatorname{Tr}(\rho_xO_i)$, bit operator $\Delta_i$, average state $S$, $S^{-1/2}$ on the support, PGM bias $\operatorname{Tr}(\Delta_iS^{-1/2}\Delta_iS^{-1/2})$, Helstrom bias $\operatorname{Tr}|\Delta_i|$. The $(n,n-2)$ code: $L_1=\sum c_iT_i$, $L_2=\sum s_iT_i$ with $c_i=\sqrt{2/n}\cos\theta_i$, $s_i=\sqrt{2/n}\sin\theta_i$, $Q_2=iL_2C$, $P_\theta=(I+L_1)(I+Q_2)/4$, the angle condition $\sum_ie^{2i\theta_i}=0$, the invariant $F(\theta)=\sum_{i<j}(4n^{-2}\sin^2(\theta_i-\theta_j))^2$ and the families $\theta(t)$ ($n=4$) and $\theta(a)$ ($n=5$). Equivalence: $\rho'_x=\Theta\rho_{\pi(x\oplus t)}\Theta^{-1}$, $O'_i=(-1)^{t_i}\Theta O_{\pi(i)}\Theta^{-1}$, $\Theta=U$ or $U\circ K$ with $U$ unitary.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Sections 2 and 5, Appendices

import Mathlib

/-!
# Suzuki (2026): optimal (n, n-1) quantum random access codes

Definitions for T. Suzuki, "Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes",
arXiv:2612.05055v1 (2026).

Bit strings `x ∈ {0,1}^n` are functions `Fin n → Bool`; bit `i` of `x` is `x i` (`true` = 1).
Operators on the auxiliary space `ℂ^N`, `N = 2^n`, are matrices indexed by `Fin n → Bool`,
with `|x⟩` the standard basis vector at `x`. A general strategy acts on `ℂ^k`
(`Matrix (Fin k) (Fin k) ℂ`); the dimension constraint is `k ≤ 2^(n-1)`.
-/

namespace Suzuki2026

open Matrix
open scoped ComplexOrder

/-- Bit strings of length `n`. -/
abbrev Bits (n : ℕ) := Fin n → Bool

variable {n : ℕ}

/-- `x ⊕ e_i`: flip bit `i`. -/
def flip (x : Bits n) (i : Fin n) : Bits n := Function.update x i (!x i)

/-- `s_i(x) = x_1 + ... + x_{i-1}` (number of ones before position `i`). -/
def prefixOnes (i : Fin n) (x : Bits n) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => k < i ∧ x k = true)).card

/-- The edge sign `η_i(x) = (-1)^{s_i(x)}`. -/
def eta (i : Fin n) (x : Bits n) : ℂ := (-1) ^ prefixOnes i x

/-- `χ_i(x) = (-1)^{x_i}`. -/
def chi (i : Fin n) (x : Bits n) : ℂ := if x i then -1 else 1

/-- Hamming distance. -/
def hamming (x z : Bits n) : ℕ := (Finset.univ.filter (fun i : Fin n => x i ≠ z i)).card

/-- Clifford generator `T_i = Z_1 ⋯ Z_{i-1} X_i`, given by its action
`T_i |x⟩ = η_i(x) |x ⊕ e_i⟩` (entry in row `y`, column `x`). -/
def T (i : Fin n) : Matrix (Bits n) (Bits n) ℂ :=
  fun y x => if y = flip x i then eta i x else 0

/-- Bit-sign operator `D_i = Σ_x (-1)^{x_i} |x⟩⟨x|`. -/
def D (i : Fin n) : Matrix (Bits n) (Bits n) ℂ := Matrix.diagonal (chi i)

/-- Parity operator `C = Z_1 ⋯ Z_n`. -/
def C (n : ℕ) : Matrix (Bits n) (Bits n) ℂ :=
  Matrix.diagonal (fun x => (-1) ^ (Finset.univ.filter (fun k : Fin n => x k = true)).card)

/-- `J = n^{-1/2} Σ_i T_i`. -/
noncomputable def J (n : ℕ) : Matrix (Bits n) (Bits n) ℂ :=
  ((Real.sqrt n)⁻¹ : ℂ) • ∑ i : Fin n, T i

/-- The rank-half projector `P_0 = (I + J)/2`. -/
noncomputable def P0 (n : ℕ) : Matrix (Bits n) (Bits n) ℂ := (1 / 2 : ℂ) • (1 + J n)

/-- Optimal bias `β_⋆ = √(1 - 1/n)`. -/
noncomputable def betaStar (n : ℕ) : ℝ := Real.sqrt (1 - 1 / (n : ℝ))

/-- `|x⟩⟨x|`. -/
def ket (x : Bits n) : Matrix (Bits n) (Bits n) ℂ := Matrix.single x x 1

/-- Canonical code state `ρ_x^can = 2 P_0 |x⟩⟨x| P_0` on `ℂ^N`. -/
noncomputable def rhoCan (x : Bits n) : Matrix (Bits n) (Bits n) ℂ :=
  (2 : ℂ) • (P0 n * ket x * P0 n)

/-- Canonical bit observable `β_⋆^{-1} P_0 D_i P_0` on `ℂ^N` (it lives on the range of `P_0`). -/
noncomputable def OCan (i : Fin n) : Matrix (Bits n) (Bits n) ℂ :=
  ((betaStar n)⁻¹ : ℂ) • (P0 n * D i * P0 n)

/-! ### General strategies on `ℂ^k` -/

/-- A density matrix: positive semidefinite with trace one. -/
def IsDensity {k : ℕ} (ρ : Matrix (Fin k) (Fin k) ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- A binary observable `O = M_0 - M_1` of a two-outcome POVM: Hermitian with `-I ≤ O ≤ I`. -/
def IsBitObservable {k : ℕ} (O : Matrix (Fin k) (Fin k) ℂ) : Prop :=
  O.IsHermitian ∧ (1 - O).PosSemidef ∧ (1 + O).PosSemidef

/-- Bit operator `Δ_i = N^{-1} Σ_x χ_i(x) ρ_x`. -/
noncomputable def bitOp {k : ℕ} (ρ : Bits n → Matrix (Fin k) (Fin k) ℂ) (i : Fin n) :
    Matrix (Fin k) (Fin k) ℂ :=
  ((2 ^ n : ℂ)⁻¹) • ∑ x, chi i x • ρ x

/-- Average bias `b̄ = (nN)^{-1} Σ_i Σ_x χ_i(x) Tr(ρ_x O_i)` (real part). -/
noncomputable def avgBias {k : ℕ} (ρ : Bits n → Matrix (Fin k) (Fin k) ℂ)
    (O : Fin n → Matrix (Fin k) (Fin k) ℂ) : ℝ :=
  ((n : ℝ) * 2 ^ n)⁻¹ * ∑ i, ∑ x, (chi i x * (ρ x * O i).trace).re

/-- Average state `S = N^{-1} Σ_x ρ_x`. -/
noncomputable def avgState {k : ℕ} (ρ : Bits n → Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  ((2 ^ n : ℂ)⁻¹) • ∑ x, ρ x

/-- `S^{-1/2}` on the support of `S` (zero on its kernel), by the functional calculus. -/
noncomputable def invSqrt {k : ℕ} (S : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  cfc (fun t : ℝ => if t = 0 then 0 else (Real.sqrt t)⁻¹) S

/-- PGM bias for bit `i`: `b_i^PGM = Tr(Δ_i S^{-1/2} Δ_i S^{-1/2})` (real part). -/
noncomputable def pgmBias {k : ℕ} (ρ : Bits n → Matrix (Fin k) (Fin k) ℂ) (i : Fin n) : ℝ :=
  (bitOp ρ i * invSqrt (avgState ρ) * bitOp ρ i * invSqrt (avgState ρ)).trace.re

/-! ### The (n, n-2) construction -/

/-- `L_1 = Σ c_i T_i`, `c_i = √(2/n) cos θ_i`. -/
noncomputable def L1 (θ : Fin n → ℝ) : Matrix (Bits n) (Bits n) ℂ :=
  ∑ i, ((Real.sqrt (2 / n) * Real.cos (θ i) : ℝ) : ℂ) • T i

/-- `L_2 = Σ s_i T_i`, `s_i = √(2/n) sin θ_i`. -/
noncomputable def L2 (θ : Fin n → ℝ) : Matrix (Bits n) (Bits n) ℂ :=
  ∑ i, ((Real.sqrt (2 / n) * Real.sin (θ i) : ℝ) : ℂ) • T i

/-- `Q_2 = i L_2 C`. -/
noncomputable def Q2 (θ : Fin n → ℝ) : Matrix (Bits n) (Bits n) ℂ := Complex.I • (L2 θ * C n)

/-- `P_θ = (I + Q_1)(I + Q_2)/4` with `Q_1 = L_1`. -/
noncomputable def Ptheta (θ : Fin n → ℝ) : Matrix (Bits n) (Bits n) ℂ :=
  (1 / 4 : ℂ) • ((1 + L1 θ) * (1 + Q2 θ))

/-- The angle condition `Σ_i e^{2iθ_i} = 0`. -/
def AngleCond (θ : Fin n → ℝ) : Prop :=
  ∑ i, Complex.exp (2 * (θ i : ℂ) * Complex.I) = 0

/-- The inequivalence invariant `F(θ) = Σ_{i<j} (4 n^{-2} sin²(θ_i - θ_j))²`. -/
noncomputable def Finv (θ : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then (4 / (n : ℝ) ^ 2 * Real.sin (θ i - θ j) ^ 2) ^ 2 else 0

/-- The (4,2) family `θ(t) = (0, π/2, t, t + π/2)` (paper, Theorem 2 and its appendix). -/
noncomputable def theta4 (t : ℝ) : Fin 4 → ℝ := ![0, Real.pi / 2, t, t + Real.pi / 2]

/-- The odd (5,3) family `θ(a) = (0, a/2, -a/2, (π+b)/2, (π-b)/2)`, `b = arccos(cos a + 1/2)`
(paper, odd `n = 5`, `m = 0`). -/
noncomputable def theta5 (a : ℝ) : Fin 5 → ℝ :=
  let b := Real.arccos (Real.cos a + 1 / 2)
  ![0, a / 2, -a / 2, (Real.pi + b) / 2, (Real.pi - b) / 2]

/-! ### Equivalence of strategies (paper, Section "Equivalence of Strategies") -/

/-- Permutation of bit positions: `[π(x)]_j = x_{π⁻¹(j)}`. -/
def permBits (π : Equiv.Perm (Fin n)) (x : Bits n) : Bits n := fun j => x (π.symm j)

/-- Bitwise XOR `x ⊕ t`. -/
def xorBits (x t : Bits n) : Bits n := fun k => xor (x k) (t k)

/-- Conjugation `M ↦ Θ M Θ⁻¹` by `Θ = U` (unitary, `anti = false`) or by the antiunitary
`Θ = U ∘ K`, `K` complex conjugation in the standard basis (`anti = true`); then
`Θ M Θ⁻¹ = U M̄ U⋆`. Every antiunitary on `ℂ^k` has this form. -/
def conjTheta {k : ℕ} (U : Matrix (Fin k) (Fin k) ℂ) (anti : Bool)
    (M : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  if anti then U * M.map star * star U else U * M * star U

/-- Transformed states `ρ'_x = Θ ρ_{π(x ⊕ t)} Θ⁻¹`. -/
def equivStates {k : ℕ} (ρ : Bits n → Matrix (Fin k) (Fin k) ℂ) (π : Equiv.Perm (Fin n))
    (t : Bits n) (U : Matrix (Fin k) (Fin k) ℂ) (anti : Bool) :
    Bits n → Matrix (Fin k) (Fin k) ℂ :=
  fun x => conjTheta U anti (ρ (permBits π (xorBits x t)))

/-- Transformed observables `O'_i = (-1)^{t_i} Θ O_{π(i)} Θ⁻¹`. -/
def equivObs {k : ℕ} (O : Fin n → Matrix (Fin k) (Fin k) ℂ) (π : Equiv.Perm (Fin n))
    (t : Bits n) (U : Matrix (Fin k) (Fin k) ℂ) (anti : Bool) :
    Fin n → Matrix (Fin k) (Fin k) ℂ :=
  fun i => chi i t • conjTheta U anti (O (π i))

/-- Two strategies on `ℂ^k` are equivalent (paper, Section "Equivalence of Strategies") if
`ρ'_x = Θ ρ_{π(x⊕t)} Θ⁻¹` and `O'_i = (-1)^{t_i} Θ O_{π(i)} Θ⁻¹` for a permutation `π`, a flip
pattern `t`, and `Θ` unitary or antiunitary. -/
def IsEquivalent {k : ℕ} (ρ : Bits n → Matrix (Fin k) (Fin k) ℂ) (O : Fin n → Matrix (Fin k) (Fin k) ℂ)
    (ρ' : Bits n → Matrix (Fin k) (Fin k) ℂ) (O' : Fin n → Matrix (Fin k) (Fin k) ℂ) : Prop :=
  ∃ (π : Equiv.Perm (Fin n)) (t : Bits n) (U : Matrix (Fin k) (Fin k) ℂ) (anti : Bool),
    U ∈ Matrix.unitaryGroup (Fin k) ℂ ∧
      (∀ x, ρ' x = equivStates ρ π t U anti x) ∧ (∀ i, O' i = equivObs O π t U anti i)

/-- Helstrom bias `b_i^H = ‖Δ_i‖_1`, the trace norm of the bit operator (`Tr |Δ_i|`, functional
calculus; `Δ_i` is Hermitian whenever the `ρ_x` are). -/
noncomputable def helstromBias {k : ℕ} (ρ : Bits n → Matrix (Fin k) (Fin k) ℂ) (i : Fin n) : ℝ :=
  (cfc (fun t : ℝ => |t|) (bitOp ρ i)).trace.re

/-- Canonical code vector `|ψ_x^can⟩ = √2 P_0 |x⟩` in `ℂ^N`. -/
noncomputable def psiCan (x : Bits n) : Bits n → ℂ := fun y => (Real.sqrt 2 : ℂ) * P0 n y x

end Suzuki2026


