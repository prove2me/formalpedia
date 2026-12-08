-- Prove2me | Definitions.hex_6d.hex_61.Def_RedundancyFreeHam_HDQI
-- name    : RedundancyFreeHam_HDQI
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:34.726477+00:00
-- url     : https://prove2.me/theorems/6d610f5c-9d6c-547f-84f3-97d06397b42e
-- title:
--   HDQI: relaxed Hamiltonian $\hat H$, coefficients $a_y$, error law $\mu_\beta$, $W_A$, coherent decoding and the channel $\Phi_v$
-- statement:
--   Let $H_v=\sum_{i=1}^m J_iv_iP_i$ on $n$ qubits with Hermitian Pauli strings $P_i$, $J_i\ge0$, $v_i\in\{\pm1\}$ (Eq. (4)); $b_i\in\mathbb F_2^{2n}$ records the X and Z exponents of $P_i$ and $By=\sum_iy_ib_i$ (Eq. (5)). With $A$ the anticommutation matrix of the $P_i$, the relaxed generators and Hamiltonian are $\hat P_i=X_i\prod_{j<i}Z_j^{A_{ij}}$ and $\hat H=\sum_iJ_i\hat P_i$ on $m$ qubits (Eq. (6)). Expanding in the ordered products $\hat P(y)=\hat P_1^{y_1}\cdots\hat P_m^{y_m}$,
--
--   $$e^{-\beta\hat H/2}=\sum_y a_y\hat P(y),\qquad \hat Z=\operatorname{tr}e^{-\beta\hat H}=\sum_y|a_y|^2,\qquad \mu_\beta(y)=\frac{|a_y|^2}{\hat Z}$$
--
--   (Eqs. (7), (9)), with the normalized trace $\operatorname{tr}$. The redundancy-free TFD is $|\hat\psi_\beta\rangle=|e^{-\beta\hat H/2}\rangle/\sqrt{\hat Z}$ and the target is $|\psi_{\beta,v}\rangle=|e^{-\beta H_v/2}\rangle/\sqrt{\operatorname{tr}e^{-\beta H_v}}$, where $|Q\rangle=(Q\otimes I)\Psi_{\rm ME}$.
--
--   The Clifford circuit $W_A$ (CNOTs $R_i\to L_i$, controlled-$Z$ between $L_i$ and $R_j$ for $j<i$ with $A_{ij}=1$, Hadamards on $R$) maps $|\hat P(y)\rangle$ to $|y\rangle|0^m\rangle$ (Eq. (11)). Coherent decoding applies the phase $v^y$ and the controlled ordered product $P(y)$ to the left halves of $n$ Bell pairs, then adds $\mathrm{Dec}(b)$ to the pilot register for the Bell label $b$ (Eq. (12)). The channel $\Phi_v$ applies $W_A$ to a state of the $2m$-qubit TFD register, discards its second register, attaches $\Psi_{\rm ME}$, decodes and discards the pilot register. The decoding failure probability is $r=\Pr_{Y\sim\mu_\beta}[\mathrm{Dec}(BY)\ne Y]$.
--
--   **Formalization Note** Signs are $v_i=(-1)^{v_i'}$ with $v'\in\{0,1\}^m$; labels in $\mathbb F_2^{2n}$ are bit vectors on two copies of the qubits (X bits, then Z bits). The decoder's Bell-basis change, addition and undo are written as the unitary $\sum_b X^{\mathrm{Dec}(b)}\otimes\Pi_b$, $\Pi_b$ the projector onto the Bell state with label $b$; this does not depend on the phase convention of the Bell basis.
-- source:
--   Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Section II, Eqs. (4)-(12), pp. 3-4; Theorem 1, p. 4; Appendix A, pp. 30-32

import Mathlib
import Definitions.hex_04.hex_8e.Def_RedundancyFreeHam_Basic

open Matrix
open scoped Kronecker

namespace RedundancyFreeHam

/-!
# Hamiltonian Decoded Quantum Interferometry (HDQI)

arXiv:2610.03697v1, Section II, Eqs. (4)–(12), pp. 3–4; Theorem 1, p. 4; Appendix A, pp. 30–32.

* Physical Hamiltonian `H_v = Σ_i J_i v_i P_i` on `n` qubits (Eq. (4)): `P_i` Hermitian Pauli
  strings, `J_i ≥ 0`, signs `v_i = (−1)^{v'_i}` encoded by `v' : Fin m → Fin 2`.
* Labels `b_i ∈ F_2^{2n}` (X and Z exponents of `P_i`, phase ignored), `B y = Σ_i y_i b_i`
  (Eq. (5)); `F_2^{2n}` is `Fin n ⊕ Fin n → Fin 2` (X bits on `inl`, Z bits on `inr`).
* `A` is the anticommutation graph of the `P_i`; the canonical redundancy-free generators
  `P̂_i = X_i ∏_{j<i} Z_j^{A_ij}` on `m` qubits and `Ĥ = Σ_i J_i P̂_i` (Eq. (6)).
* Ordered products `P̂(y) = P̂_1^{y_1} ⋯ P̂_m^{y_m}`; `e^{−βĤ/2} = Σ_y a_y P̂(y)` with
  `a_y = tr(P̂(y)† e^{−βĤ/2})` (normalized trace, `P̂(y)` orthonormal);
  `Ẑ = tr e^{−βĤ} = Σ_y |a_y|²`; error distribution `μ_β(y) = |a_y|²/Ẑ` (Eqs. (7), (9)).
* `|Q⟩ = (Q ⊗ I)Ψ_ME`; redundancy-free TFD `|ψ̂_β⟩ = |e^{−βĤ/2}⟩/√Ẑ`; target
  `|ψ_{β,v}⟩ = |e^{−βH_v/2}⟩/√tr(e^{−βH_v})` (Eq. (16)).
* `W_A` (Eq. (11)): CNOTs `R_i → L_i`, controlled-`Z` between `L_i` and `R_j` (`j < i`,
  `A_ij = 1`), Hadamards on `R`; it maps `|P̂(y)⟩` to `|y⟩|0^m⟩`.
* Coherent decoding (Eq. (12)): on the pilot register `|y⟩` and `n` Bell pairs, apply the phase
  `v^y` and the controlled ordered product `P(y)` to the left halves, then (Bell basis change,
  add `Dec(b)` to the pilot register, undo the Bell basis change), i.e. the unitary
  `Σ_b X^{Dec(b)} ⊗ Π_b`, `Π_b` the projector onto the Bell state with label `b`. The channel
  `Φ_v` on the `2m`-qubit TFD register is: `W_A`, discard its second `m`-qubit register, attach
  `Ψ_ME` on `2n` qubits, apply the decoding unitary, discard the pilot register.
* The physical output with the exact pilot is `ρ_v = Φ_v(|ψ̂_β⟩⟨ψ̂_β|)`, which equals
  `Tr_1 |Ψ_v⟩⟨Ψ_v|` for the state `|Ψ_v⟩` of Eq. (12).
-/

/-- Ordered product `T_1^{y_1} T_2^{y_2} ⋯ T_m^{y_m}`. -/
def orderedProd {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (T : Fin m → Matrix κ κ ℂ)
    (y : Fin m → Fin 2) : Matrix κ κ ℂ :=
  ((List.finRange m).map (fun i => if y i = 1 then T i else 1)).prod

/-- The canonical redundancy-free generators `P̂_i` of a graph `A` on `Fin m`. -/
def relaxedGen {m : ℕ} (A : SimpleGraph (Fin m)) [DecidableRel A.Adj] (i : Fin m) :
    Matrix (QBasis (Fin m)) (QBasis (Fin m)) ℂ :=
  pauliString (canonicalString A i)

/-- The relaxed Hamiltonian `Ĥ = Σ_i J_i P̂_i` (Eq. (6)). -/
def relaxedHam {m : ℕ} (A : SimpleGraph (Fin m)) [DecidableRel A.Adj] (J : Fin m → ℝ) :
    Matrix (QBasis (Fin m)) (QBasis (Fin m)) ℂ :=
  hamiltonian J (relaxedGen A)

/-- Normalized trace `tr M = Tr M / dim`. -/
noncomputable def ntr {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ) : ℂ :=
  ((Fintype.card κ : ℂ))⁻¹ * M.trace

/-- Coefficients `a_y = tr(P̂(y)† e^{−βĤ/2})` of `e^{−βĤ/2} = Σ_y a_y P̂(y)` (Eq. (7)). -/
noncomputable def hdqiCoeff {m : ℕ} (A : SimpleGraph (Fin m)) [DecidableRel A.Adj]
    (J : Fin m → ℝ) (β : ℝ) (y : Fin m → Fin 2) : ℂ :=
  ntr ((orderedProd (relaxedGen A) y)ᴴ * NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • relaxedHam A J))

/-- `Ẑ = tr e^{−βĤ}` (normalized trace, Eq. (7)). -/
noncomputable def hdqiZ {m : ℕ} (A : SimpleGraph (Fin m)) [DecidableRel A.Adj]
    (J : Fin m → ℝ) (β : ℝ) : ℝ :=
  (ntr (NormedSpace.exp (-(β : ℂ) • relaxedHam A J))).re

/-- The HDQI error distribution `μ_β(y) = |a_y|²/Ẑ` (Eq. (9)). -/
noncomputable def hdqiMu {m : ℕ} (A : SimpleGraph (Fin m)) [DecidableRel A.Adj]
    (J : Fin m → ℝ) (β : ℝ) (y : Fin m → Fin 2) : ℝ :=
  ‖hdqiCoeff A J β y‖ ^ 2 / hdqiZ A J β

/-- Label `b(P) ∈ F_2^{2n}` of a Pauli string: X bits on `inl`, Z bits on `inr`. -/
def pauliLabel {n : ℕ} (P : Fin n → Fin 4) : Fin n ⊕ Fin n → Fin 2
  | Sum.inl q => xBit (P q)
  | Sum.inr q => zBit (P q)

/-- `B y = Σ_i y_i b_i` (Eq. (5)). -/
def syndrome {n m : ℕ} (P : Fin m → Fin n → Fin 4) (y : Fin m → Fin 2) : Fin n ⊕ Fin n → Fin 2 :=
  fun q => ∑ i, y i * pauliLabel (P i) q

/-- The Pauli string (phase-free) with label `b`. -/
def labelString {n : ℕ} (b : Fin n ⊕ Fin n → Fin 2) : Fin n → Fin 4 :=
  fun q => letterOf (b (Sum.inl q)) (b (Sum.inr q))

/-- `v^y = ∏_i v_i^{y_i}` with `v_i = (−1)^{v' i}`. -/
def signPow {m : ℕ} (v y : Fin m → Fin 2) : ℂ := (-1 : ℂ) ^ (∑ i, ((v i).val * (y i).val))

/-- The signed physical Hamiltonian `H_v = Σ_i J_i v_i P_i` (Eq. (4)). -/
def physHam {n m : ℕ} (P : Fin m → Fin n → Fin 4) (J : Fin m → ℝ) (v : Fin m → Fin 2) :
    Matrix (QBasis (Fin n)) (QBasis (Fin n)) ℂ :=
  ∑ i, ((J i : ℂ) * (-1 : ℂ) ^ (v i).val) • pauliString (P i)

/-- The redundancy-free TFD `|ψ̂_β⟩ = |e^{−βĤ/2}⟩/√Ẑ` on `2m` qubits (`L × R`). -/
noncomputable def relaxedTFD {m : ℕ} (A : SimpleGraph (Fin m)) [DecidableRel A.Adj]
    (J : Fin m → ℝ) (β : ℝ) : QBasis (Fin m) × QBasis (Fin m) → ℂ :=
  fun p => ((Real.sqrt (hdqiZ A J β) : ℝ) : ℂ)⁻¹ *
    ketOp (NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • relaxedHam A J)) p

/-- The target `|ψ_{β,v}⟩ = |e^{−βH_v/2}⟩/√tr(e^{−βH_v})` on `2n` qubits (Eq. (16)). -/
noncomputable def targetTFD {n m : ℕ} (P : Fin m → Fin n → Fin 4) (J : Fin m → ℝ) (β : ℝ)
    (v : Fin m → Fin 2) : QBasis (Fin n) × QBasis (Fin n) → ℂ :=
  fun p => ((Real.sqrt (ntr (NormedSpace.exp (-(β : ℂ) • physHam P J v))).re : ℝ) : ℂ)⁻¹ *
    ketOp (NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • physHam P J v)) p

/-- The Clifford circuit `W_A` (Eq. (11)) on `L × R`:
`W_A |a, z⟩ = 2^{−m/2} (−1)^{Σ_{j<i} A_ij (a+z)_i z_j} Σ_w (−1)^{z·w} |a + z, w⟩`. -/
noncomputable def cliffordW {m : ℕ} (A : SimpleGraph (Fin m)) [DecidableRel A.Adj] :
    Matrix (QBasis (Fin m) × QBasis (Fin m)) (QBasis (Fin m) × QBasis (Fin m)) ℂ :=
  fun yw az =>
    if yw.1 = az.1 + az.2 then
      ((Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ)⁻¹ *
        (-1 : ℂ) ^ ((∑ i : Fin m, ∑ j : Fin m,
            (if j < i ∧ A.Adj i j then (yw.1 i).val * (az.2 j).val else 0)) +
          ∑ i : Fin m, (az.2 i).val * (yw.2 i).val)
    else 0

/-- Shift of the pilot register by `d`: `|y⟩ ↦ |y + d⟩`. -/
def shiftOp {m : ℕ} (d : Fin m → Fin 2) : Matrix (QBasis (Fin m)) (QBasis (Fin m)) ℂ :=
  fun y y' => if y = y' + d then 1 else 0

/-- Projector onto the Bell state `|σ_b⟩ = (σ_b ⊗ I)Ψ_ME` with label `b`. -/
noncomputable def bellProj {n : ℕ} (b : Fin n ⊕ Fin n → Fin 2) :
    Matrix (QBasis (Fin n) × QBasis (Fin n)) (QBasis (Fin n) × QBasis (Fin n)) ℂ :=
  proj (ketOp (pauliString (labelString b)))

/-- The coherent decoding unitary of Eq. (12): first `|y⟩ ⊗ φ ↦ v^y |y⟩ ⊗ (P(y) ⊗ I)φ`, then
`Σ_b X^{Dec(b)} ⊗ Π_b`. -/
noncomputable def decodeUnitary {n m : ℕ} (P : Fin m → Fin n → Fin 4)
    (Dec : (Fin n ⊕ Fin n → Fin 2) → (Fin m → Fin 2)) (v : Fin m → Fin 2) :
    Matrix (QBasis (Fin m) × (QBasis (Fin n) × QBasis (Fin n)))
      (QBasis (Fin m) × (QBasis (Fin n) × QBasis (Fin n))) ℂ :=
  let C : Matrix (QBasis (Fin m) × (QBasis (Fin n) × QBasis (Fin n)))
      (QBasis (Fin m) × (QBasis (Fin n) × QBasis (Fin n))) ℂ :=
    fun yx y'x' => if yx.1 = y'x'.1 then
      signPow v yx.1 * (orderedProd (fun i => pauliString (P i)) yx.1 ⊗ₖ
        (1 : Matrix (QBasis (Fin n)) (QBasis (Fin n)) ℂ)) yx.2 y'x'.2 else 0
  (∑ b : Fin n ⊕ Fin n → Fin 2, shiftOp (Dec b) ⊗ₖ bellProj b) * C

/-- The HDQI channel `Φ_v` from the `2m`-qubit TFD register to the `2n`-qubit physical register:
`W_A`, discard the second register, attach `Ψ_ME`, decode coherently, discard the pilot. -/
noncomputable def hdqiChannel {n m : ℕ} (P : Fin m → Fin n → Fin 4)
    (Dec : (Fin n ⊕ Fin n → Fin 2) → (Fin m → Fin 2)) (v : Fin m → Fin 2)
    (σ : Matrix (QBasis (Fin m) × QBasis (Fin m)) (QBasis (Fin m) × QBasis (Fin m)) ℂ) :
    Matrix (QBasis (Fin n) × QBasis (Fin n)) (QBasis (Fin n) × QBasis (Fin n)) ℂ :=
  let pilot := traceB (cliffordW (acGraph P) * σ * (cliffordW (acGraph P))ᴴ)
  let U := decodeUnitary P Dec v
  traceA (U * (pilot ⊗ₖ proj (ketOp (1 : Matrix (QBasis (Fin n)) (QBasis (Fin n)) ℂ))) * Uᴴ)

/-- Decoding failure probability `r = Pr_{Y∼μ_β}[Dec(BY) ≠ Y]`. -/
noncomputable def decodeFail {n m : ℕ} (P : Fin m → Fin n → Fin 4) (J : Fin m → ℝ) (β : ℝ)
    (Dec : (Fin n ⊕ Fin n → Fin 2) → (Fin m → Fin 2)) : ℝ :=
  ∑ y : Fin m → Fin 2, if Dec (syndrome P y) ≠ y then hdqiMu (acGraph P) J β y else 0

end RedundancyFreeHam


