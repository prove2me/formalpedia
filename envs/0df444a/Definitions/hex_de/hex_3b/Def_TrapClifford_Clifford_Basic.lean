-- Prove2me | Definitions.hex_de.hex_3b.Def_TrapClifford_Clifford_Basic
-- name    : TrapClifford_Clifford_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:51.874611+00:00
-- url     : https://prove2.me/theorems/de3b27b4-1822-5032-b7c2-a5248f1b1669
-- title:
--   Pauli labels, signed tableaux, $\bar{\mathcal C}_n$, Hadamard-free $F(a,b,\Gamma,\Delta)$, $\mathrm{tab}$ and $\mathrm{tab}^{-1}$
-- statement:
--   Over $\mathbb F_2$, a **Pauli label** $(a,b)\in\mathbb F_2^n\times\mathbb F_2^n$ (generators ordered $X_1,\dots,X_n,Z_1,\dots,Z_n$) names the Hermitian Pauli operator
--   $$P(a,b)=i^{a\cdot b}X^aZ^b,\qquad P(a,b)|x\rangle=i^{a\cdot b}(-1)^{b\cdot x}|x\oplus a\rangle .$$
--   A **signed tableau** $(S,s)$ has a $2n\times2n$ matrix $S$ and signs $s\in\mathbb F_2^{2n}$. A unitary $U$ has tableau $(S,s)$ if $U g_kU^\dagger=(-1)^{s_k}P(S_{\cdot k})$ for every generator $g_k$. $\bar{\mathcal C}_n$, the Clifford group modulo global phase, is represented by the set of signed tableaux of unitaries: a unitary has a tableau exactly when it is Clifford, and the tableau determines it up to phase. $\mathrm{Unif}(\bar{\mathcal C}_n)$ is the uniform law on this finite set. The operator's classical action on labels is $p\mapsto Sp$.
--
--   **Hadamard-free Cliffords** (Section 3.1). For $a,b\in\mathbb F_2^n$, $\Gamma\in\mathrm{Sym}_n$, $\Delta\in\mathrm{GL}(n,\mathbb F_2)$,
--   $$F(a,b,\Gamma,\Delta)|x\rangle=i^{Q_\Gamma(x)}(-1)^{b^T\Delta x}|\Delta x\oplus a\rangle,\qquad Q_\Gamma(x)=\sum_j\Gamma_{jj}x_j+2\sum_{j<k}\Gamma_{jk}x_jx_k\pmod 4 .$$
--   $\bar{\mathcal F}_n$ is the set of these operators, and $\bar{\mathcal B}_n$ (the Borel subgroup) restricts to $\Delta\in L^*_n$. The parametrization is injective modulo phase, so $\mathrm{Unif}(H)$ is the uniform law on parameters. The tableau actions (pp. 18, 20) are
--   $$\mathrm{tab}(F,[p_1,p_2]^T)=[\Delta p_1,\ \Delta^{-T}(\Gamma p_1+p_2)]^T,\qquad\mathrm{tab}^{-1}(F,[p_1,p_2]^T)=[\Delta^{-1}p_1,\ \Gamma\Delta^{-1}p_1+\Delta^Tp_2]^T .$$
--   Tableaux and parameters have fixed bit encodings, which are what a distinguisher receives.
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, Section 3 (p. 17); Section 3.1 (pp. 17–18); Section 3.2 (pp. 18, 20)

import Mathlib
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN

set_option autoImplicit false

open Matrix

namespace TrapClifford

/-!
# Pauli labels, signed tableaux, the Clifford group modulo phase, Hadamard-free Cliffords

Hhan–Lee, arXiv:2610.01848v1, Section 3 (p. 17), Section 3.1 (pp. 17–18), Section 3.2 (pp. 18–20).
The field is `F₂ = ZMod 2`. A Pauli label is `(a, b) ∈ F₂^n × F₂^n`, generators ordered
`X₁, …, Xₙ, Z₁, …, Zₙ` (the `inl` and `inr` coordinates).
-/

/-- Pauli labels `(a, b)`: `inl j ↦ a_j` (the `X` part), `inr j ↦ b_j` (the `Z` part). -/
abbrev PauliLabel (n : ℕ) : Type := Fin n ⊕ Fin n → ZMod 2

/-- A basis string as a vector over `F₂`. -/
def zb {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 := fun j => if x j then 1 else 0

/-- A vector over `F₂` as a basis string. -/
def toBits {n : ℕ} (v : Fin n → ZMod 2) : Fin n → Bool := fun j => decide (v j = 1)

/-- The Hermitian Pauli operator with label `(a, b)`: `i^{a·b} X^a Z^b`, acting by
`|x⟩ ↦ i^{a·b} (−1)^{b·x} |x ⊕ a⟩`. -/
noncomputable def pauliOp {n : ℕ} (v : PauliLabel n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x =>
    if y = toBits (zb x + fun j => v (Sum.inl j)) then
      Complex.I ^ (∑ j, (v (Sum.inl j)).val * (v (Sum.inr j)).val) *
        (-1 : ℂ) ^ (∑ j, (v (Sum.inr j)).val * (zb x j).val)
    else 0

/-- A signed tableau `(S, s)`: column `k` of `S` is the label of the image of the `k`-th
generator, `s_k` its sign. -/
abbrev SignedTableau (n : ℕ) : Type :=
  Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) × (Fin n ⊕ Fin n → ZMod 2)

/-- `U` has signed tableau `τ = (S, s)`: for every generator `g_k`,
`U g_k U† = (−1)^{s_k} P(S_{·k})`. -/
def HasTableau {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (τ : SignedTableau n) :
    Prop :=
  ∀ k : Fin n ⊕ Fin n,
    U * pauliOp (Pi.single k 1) * Uᴴ = ((-1 : ℂ) ^ (τ.2 k).val) • pauliOp (fun i => τ.1 i k)

/-- `C̄_n`, the `n`-qubit Clifford group modulo global phase, represented by the signed tableaux
of Clifford unitaries (a unitary has a signed tableau exactly when it is Clifford, and the
tableau determines it up to phase). `Unif(C̄_n)` is the uniform law on this finite set. -/
def cliffTab (n : ℕ) : Set (SignedTableau n) :=
  {τ | ∃ U ∈ unitaryGroup (Fin n → Bool) ℂ, HasTableau U τ}

/-- A unitary with signed tableau `τ` (unique up to phase; the identity if there is none). -/
noncomputable def tabUnitary {n : ℕ} (τ : SignedTableau n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  open Classical in
  if h : ∃ U, U ∈ unitaryGroup (Fin n → Bool) ℂ ∧ HasTableau U τ then Classical.choose h else 1

/-- The tableau matrix acting on labels listed as `(a₁…aₙ, b₁…bₙ) ∈ F₂^{2n}`. -/
def tabFin {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) :
    Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2) :=
  S.reindex finSumFinEquiv finSumFinEquiv

/-- Word encoding (bits) of a signed tableau: the `2n × 2n` matrix row by row, then the signs. -/
noncomputable def encTableau {n : ℕ} (τ : SignedTableau n) : List ℕ :=
  encMat (tabFin τ.1) ++ encVec (fun i : Fin (n + n) => τ.2 (finSumFinEquiv.symm i))

/-! ## Hadamard-free Cliffords (Section 3.1) -/

/-- Parameters `(a, b, Γ, Δ)` of a Hadamard-free Clifford. -/
abbrev HFParam (n : ℕ) : Type :=
  (Fin n → ZMod 2) × (Fin n → ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2) ×
    Matrix (Fin n) (Fin n) (ZMod 2)

/-- The parameter sets of `F̄_n` (`borel = false`: `a, b ∈ F₂^n`, `Γ ∈ Sym_n`,
`Δ ∈ GL(n, F₂)`) and of the Borel subgroup `B̄_n` (`borel = true`: moreover `Δ ∈ L*_n`). The
parametrization is injective modulo phase, so `Unif(H)` is the uniform law on parameters. -/
def hfParams (n : ℕ) (borel : Bool) : Set (HFParam n) :=
  {p | p.2.2.1ᵀ = p.2.2.1 ∧ IsUnit p.2.2.2.det ∧ (borel = true → p.2.2.2 ∈ invLower (ZMod 2) n)}

/-- The quadratic phase `Q_Γ(x) = Σ_j Γ_jj x_j + 2 Σ_{j<k} Γ_jk x_j x_k` (taken mod 4 through
`i^{Q_Γ(x)}`). -/
def quadPhase {n : ℕ} (Γ : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → Bool) : ℕ :=
  (∑ j, (Γ j j).val * (zb x j).val) +
    2 * ∑ j, ∑ k, if j < k then (Γ j k).val * (zb x j).val * (zb x k).val else 0

/-- **`F(a, b, Γ, Δ)`** (p. 17): `F|x⟩ = i^{Q_Γ(x)} (−1)^{bᵀΔx} |Δx ⊕ a⟩`. -/
noncomputable def hfUnitary {n : ℕ} (p : HFParam n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x =>
    if y = toBits (p.2.2.2 *ᵥ zb x + p.1) then
      Complex.I ^ quadPhase p.2.2.1 x * (-1 : ℂ) ^ (p.2.1 ⬝ᵥ (p.2.2.2 *ᵥ zb x)).val
    else 0

/-- **`tab(F, ·)`** (p. 18): `[p₁, p₂] ↦ [Δp₁, Δ^{−T}(Γp₁ + p₂)]`, i.e. the block matrix
`[[Δ, 0], [Δ^{−T}Γ, Δ^{−T}]]`. -/
noncomputable def tabHF {n : ℕ} (p : HFParam n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromBlocks p.2.2.2 0 ((p.2.2.2⁻¹)ᵀ * p.2.2.1) (p.2.2.2⁻¹)ᵀ

/-- **`tab⁻¹(F, ·)`** (p. 20): `[p₁, p₂] ↦ [Δ⁻¹p₁, ΓΔ⁻¹p₁ + Δᵀp₂]`. -/
noncomputable def tabInvHF {n : ℕ} (p : HFParam n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromBlocks p.2.2.2⁻¹ 0 (p.2.2.1 * p.2.2.2⁻¹) p.2.2.2ᵀ

/-- Word encoding of parameters `(a, b, Γ, Δ)`. -/
noncomputable def encHF {n : ℕ} (p : HFParam n) : List ℕ :=
  encVec p.1 ++ encVec p.2.1 ++ encMat p.2.2.1 ++ encMat p.2.2.2

end TrapClifford


