-- Prove2me | Definitions.hex_df.hex_7a.Def_PbitQKD_RhoH
-- name    : PbitQKD_RhoH
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:22.267685+00:00
-- url     : https://prove2.me/theorems/df7af240-c26b-5da1-8bf2-7879283b26c6
-- title:
--   The state $\rho_H(p,\kappa)$ of Eqs. (13)-(17), partial transpose on $BB'$, the untwisting $U_H$ and the operational channel on $BB'$
-- statement:
--   Four qubits $A,B,A',B'$ in the order $((A,B),(A',B'))$; Alice holds $AA'$, Bob $BB'$. For a vector $v$, $\operatorname{proj}v=|v\rangle\langle v|$.
--
--   - Bell states (Eqs. (13)-(14)): $\psi_{0,1}=(|00\rangle\pm|11\rangle)/\sqrt2$, $\psi_{2,3}=(|01\rangle\pm|10\rangle)/\sqrt2$; $\chi_\pm=\tfrac12(\sqrt{2\pm\sqrt2}|00\rangle\pm\sqrt{2\mp\sqrt2}|11\rangle)$ (Eq. (15)).
--   - $\rho^{(0)}=\tfrac12(|00\rangle\langle00|+\psi_2)$, $\rho^{(1)}=\tfrac12(|11\rangle\langle11|+\psi_3)$, $\rho^{(2)}=\chi_+$, $\rho^{(3)}=\chi_-$ (Eq. (17)); $q=(p/2,p/2,(1-p)/2,(1-p)/2)$.
--   - $\rho_H(p,\kappa)=(1-\kappa)\sum_iq_i\,\psi_{i,AB}\otimes\rho^{(i)}_{A'B'}+\kappa I/16$ (Eq. (16)); $\Phi\otimes\Phi=\psi_{0,AB}\otimes\psi_{0,A'B'}$.
--   - $\operatorname{Tr}_{BB'}$, $\operatorname{Tr}_{A'B'}$; $\rho^{T_{BB'}}$ the partial transpose of Bob's $BB'$ in the computational basis.
--   - $I_{AA'}\otimes K$ for an operator $K$ on $BB'$; $(I\otimes\mathcal N)(\rho)=\sum_l (I\otimes K_l)\rho(I\otimes K_l)^\dagger$ for a Kraus channel; $(I\otimes R)(\rho)=\operatorname{Tr}_{BB'}\rho\otimes I_{BB'}/4$, the completely randomizing channel.
--   - $M_0=\operatorname{diag}(\tfrac12\sqrt{2+\sqrt2},\tfrac12\sqrt{2-\sqrt2})$, $M_1=\operatorname{diag}(\tfrac12\sqrt{2-\sqrt2},\tfrac12\sqrt{2+\sqrt2})$ (Eqs. (21)-(22)); the six Kraus operators $\sqrt{p/2}\,I\otimes|0\rangle\langle0|$, $\sqrt{p/2}\,\sigma_z\otimes|1\rangle\langle1|$, $\sqrt{p/4}\,\sigma_z\otimes\sigma_y$, $\sqrt{p/4}\,I\otimes\sigma_x$, $\sqrt{1-p}\,\sigma_x\otimes M_0$, $\sqrt{1-p}\,\sigma_y\otimes\sigma_zM_1$ on $BB'$, and the six branch states with their probabilities (p. 11).
--   - $CZ_{A,A'}$: the controlled-$\sigma_z$ between $A$ and $A'$; $U_H(V_1,V_2)=CZ_{A,A'}\cdot\big((|00\rangle\langle00|+|11\rangle\langle11|)_{AB}\otimes V_1+(|01\rangle\langle01|+|10\rangle\langle10|)_{AB}\otimes V_2\big)$ (Eq. (20)); $\sigma_{AB}=(1-\kappa)(p\psi_0+(1-p)\psi_2)+\kappa I/4$ (Eq. (18)).
--
--   **Formalization Note** Eq. (14) prints $(|01\rangle\pm|01\rangle)/\sqrt2$; the Bell states $(|01\rangle\pm|10\rangle)/\sqrt2$ are meant (Eq. (19) needs $|00\rangle,|11\rangle,\psi_2,\psi_3$ orthonormal). Eq. (20)'s left factor, printed $|11\rangle\langle11|_{AB}\otimes\sigma_{zA'}\otimes I_{B'}$, is not unitary; the text calls it "effectively a controlled-$\sigma_z$ from $A'$ to $A$", which is $CZ_{A,A'}$. $M_0,M_1$ are measurement (Kraus) operators: $M_0^\dagger M_0+M_1^\dagger M_1=I$.
-- source:
--   Horodecki, Horodecki, Horodecki, Leung, Oppenheim, arXiv:quant-ph/0608195v4, Sec. IV, Eqs. (13)-(22), p. 10-11

import Mathlib
import Definitions.hex_67.hex_13.Def_PbitQKD_Twisting
import Definitions.hex_b1.hex_0b.Def_BBPSSW_Distill_pauli
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

/-!
# The state `ρ_H(p, κ)` of Sec. IV, its untwisting and the operational channel

K. Horodecki, M. Horodecki, P. Horodecki, D. Leung, J. Oppenheim, *Quantum key distribution based on
private states: unconditional security over untrusted channels with zero quantum capacity*,
arXiv:quant-ph/0608195v4, Sec. IV, pp. 10-11, Eqs. (13)-(22).

Registers: four qubits `A, B, A', B'` (basis `Fin 2` each). Alice holds `AA'`, Bob holds `BB'`.
Operators on the four qubits are matrices indexed by `Reg = (A × B) × (A' × B')`, so that
`X_{AB} ⊗ Y_{A'B'}` is the Kronecker product `X ⊗ₖ Y`, and the untwisting operation of Eq. (20) has the
twisting form `Σ |ij⟩⟨ij|_{AB} ⊗ U_{ij}` of `Def_PbitQKD_Twisting` with shield `A'B' = Fin 2 × Fin 2`.

Corrections used (disclosed in the theorem items):
* Eq. (14) prints `|ψ_{2,3}⟩ = (|01⟩ ± |01⟩)/√2`; read `(|01⟩ ± |10⟩)/√2`, the Bell states.
* The left factor of Eq. (20), printed `|11⟩⟨11|_{AB} ⊗ σ_{zA'} ⊗ I_{B'}`, is the controlled-`σ_z`
  between `A` and `A'` that the text names ("effectively a controlled-σz from A′ to A"): `czAA`.
* `M_0, M_1` of (21)-(22) are measurement (Kraus) operators (`M_0†M_0 + M_1†M_1 = I`).
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace PbitQKD

/-- Two qubits, basis `|ab⟩ = (a, b)`. -/
abbrev Q2 := Fin 2 × Fin 2

/-- The four qubits of Sec. IV in the order `((A, B), (A', B'))`. -/
abbrev Reg := Q2 × Q2

/-- The rank-one operator `|v⟩⟨v|` (the paper's shorthand `ψ` for `|ψ⟩⟨ψ|`, p. 10). -/
def proj {ι : Type} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec v (star v)

/-- The two-qubit computational basis vector `|ab⟩`. -/
def ket2 (a b : Fin 2) : Q2 → ℂ :=
  fun x => if x = (a, b) then 1 else 0

/-- The Bell states of Eqs. (13)-(14), p. 11: `ψ_{0,1} = (|00⟩ ± |11⟩)/√2`,
`ψ_{2,3} = (|01⟩ ± |10⟩)/√2` (Eq. (14) repaired: the paper prints `|01⟩ ± |01⟩`). -/
def bell : Fin 4 → Q2 → ℂ :=
  ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket2 0 0 + ket2 1 1),
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket2 0 0 - ket2 1 1),
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket2 0 1 + ket2 1 0),
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket2 0 1 - ket2 1 0)]

/-- `|χ_+⟩ = ½(√(2+√2)|00⟩ + √(2−√2)|11⟩)`, Eq. (15), p. 11. -/
def chiPlus : Q2 → ℂ :=
  (1 / 2 : ℂ) • (((Real.sqrt (2 + Real.sqrt 2) : ℝ) : ℂ) • ket2 0 0 +
    ((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ) • ket2 1 1)

/-- `|χ_−⟩ = ½(√(2−√2)|00⟩ − √(2+√2)|11⟩)`, Eq. (15), p. 11. -/
def chiMinus : Q2 → ℂ :=
  (1 / 2 : ℂ) • (((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ) • ket2 0 0 -
    ((Real.sqrt (2 + Real.sqrt 2) : ℝ) : ℂ) • ket2 1 1)

/-- The shield states of Eq. (17), p. 11: `ρ^(0) = ½(|00⟩⟨00| + ψ_2)`, `ρ^(1) = ½(|11⟩⟨11| + ψ_3)`,
`ρ^(2) = χ_+`, `ρ^(3) = χ_−`, on `A'B'`. -/
def shieldState : Fin 4 → Matrix Q2 Q2 ℂ :=
  ![(1 / 2 : ℂ) • (proj (ket2 0 0) + proj (bell 2)),
    (1 / 2 : ℂ) • (proj (ket2 1 1) + proj (bell 3)),
    proj chiPlus,
    proj chiMinus]

/-- The weights `q_0 = q_1 = p/2`, `q_2 = q_3 = (1−p)/2` of Eq. (16), p. 11. -/
def weightQ (p : ℝ) : Fin 4 → ℝ :=
  ![p / 2, p / 2, (1 - p) / 2, (1 - p) / 2]

/-- The state of Eq. (16), p. 11:
`ρ_H(p, κ) = (1 − κ) Σ_i q_i ψ_{i,AB} ⊗ ρ^(i)_{A'B'} + κ I/16`. -/
def rhoH (p κ : ℝ) : Matrix Reg Reg ℂ :=
  ((1 - κ : ℝ) : ℂ) • ∑ i : Fin 4, ((weightQ p i : ℝ) : ℂ) • (proj (bell i) ⊗ₖ shieldState i) +
    ((κ / 16 : ℝ) : ℂ) • (1 : Matrix Reg Reg ℂ)

/-- `Φ_{AB} ⊗ Φ_{A'B'}` (p. 10): the product of the two-qubit maximally entangled states
`Φ = |ψ_0⟩⟨ψ_0|` on `AB` and on `A'B'`. -/
def phiPhi : Matrix Reg Reg ℂ :=
  proj (bell 0) ⊗ₖ proj (bell 0)

/-- The reduced state on Alice's `AA'`: `Tr_{BB'} ρ`, indexed by `(a, a') ∈ A × A'`. -/
def traceBob (ρ : Matrix Reg Reg ℂ) : Matrix Q2 Q2 ℂ :=
  fun a c => ∑ b : Fin 2, ∑ b' : Fin 2, ρ ((a.1, b), (a.2, b')) ((c.1, b), (c.2, b'))

/-- The partial transpose `ρ^{T_2}` on Bob's party `BB'` (the "second system" of the cut `AA' : BB'`,
p. 11), in the computational basis: the `B` and `B'` indices of row and column are exchanged. -/
def ptBob (ρ : Matrix Reg Reg ℂ) : Matrix Reg Reg ℂ :=
  fun x y => ρ ((x.1.1, y.1.2), (x.2.1, y.2.2)) ((y.1.1, x.1.2), (y.2.1, x.2.2))

/-- The partial trace `Tr_{A'B'}` over the shield, leaving an operator on `AB`. -/
def traceShield (ρ : Matrix Reg Reg ℂ) : Matrix Q2 Q2 ℂ :=
  fun x y => ∑ s : Q2, ρ (x, s) (y, s)

/-- An operator `K` on Bob's `BB'` (indexed `(b, b')`), as the operator `I_{AA'} ⊗ K` on `Reg`. -/
def liftBob (Kb : Matrix Q2 Q2 ℂ) : Matrix Reg Reg ℂ :=
  fun x y => if x.1.1 = y.1.1 ∧ x.2.1 = y.2.1 then Kb (x.1.2, x.2.2) (y.1.2, y.2.2) else 0

/-- `(I_{AA'} ⊗ 𝒩_{BB'})(ρ)` for a channel `𝒩` on Bob's `BB'` given in Kraus form. -/
def applyBob (N : WildeQIT.QChannel Q2 Q2) (ρ : Matrix Reg Reg ℂ) : Matrix Reg Reg ℂ :=
  ∑ i, liftBob (N.K i) * ρ * (liftBob (N.K i))ᴴ

/-- `(I_{AA'} ⊗ R_{BB'})(ρ)` for the completely randomizing channel `R(X) = Tr(X) I_{BB'}/4` on `BB'`
(p. 11): `Tr_{BB'} ρ ⊗ I_{BB'}/4`. -/
def randomizeBob (ρ : Matrix Reg Reg ℂ) : Matrix Reg Reg ℂ :=
  fun x y => traceBob ρ (x.1.1, x.2.1) (y.1.1, y.2.1) *
    (if x.1.2 = y.1.2 ∧ x.2.2 = y.2.2 then (1 / 4 : ℂ) else 0)

/-- The one-qubit projector `|0⟩⟨0|` or `|1⟩⟨1|`. -/
def qubitProj (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun b => if b = a then 1 else 0

/-- `M_0` of Eq. (21), p. 11: `diag(½√(2+√2), ½√(2−√2))`. -/
def measM0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((Real.sqrt (2 + Real.sqrt 2) / 2 : ℝ) : ℂ),
    ((Real.sqrt (2 - Real.sqrt 2) / 2 : ℝ) : ℂ)]

/-- `M_1` of Eq. (22), p. 11: `diag(½√(2−√2), ½√(2+√2))`. -/
def measM1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((Real.sqrt (2 - Real.sqrt 2) / 2 : ℝ) : ℂ),
    ((Real.sqrt (2 + Real.sqrt 2) / 2 : ℝ) : ℂ)]

/-- The six branches of the operation on `BB'` (p. 11), as Kraus operators on `BB'` (indexed
`(b, b')`, an operator `X_B ⊗ Y_{B'}` is `X ⊗ₖ Y`), each including the square root of its weight:
(1a) `√(p/2) I_B ⊗ |0⟩⟨0|_{B'}`, (1b) `√(p/2) σ_{zB} ⊗ |1⟩⟨1|_{B'}`,
(2) `√(p/4) σ_{zB} ⊗ σ_{yB'}`, (3) `√(p/4) I_B ⊗ σ_{xB'}`,
(4a) `√(1−p) σ_{xB} ⊗ M_{0B'}`, (4b) `√(1−p) σ_{yB} ⊗ (σ_z M_1)_{B'}`. -/
def krausN0 (p : ℝ) : Fin 6 → Matrix Q2 Q2 ℂ :=
  ![((Real.sqrt (p / 2) : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ qubitProj 0),
    ((Real.sqrt (p / 2) : ℝ) : ℂ) • (BBPSSW.Distill.pauli .z ⊗ₖ qubitProj 1),
    ((Real.sqrt (p / 4) : ℝ) : ℂ) • (BBPSSW.Distill.pauli .z ⊗ₖ BBPSSW.Distill.pauli .y),
    ((Real.sqrt (p / 4) : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ BBPSSW.Distill.pauli .x),
    ((Real.sqrt (1 - p) : ℝ) : ℂ) • (BBPSSW.Distill.pauli .x ⊗ₖ measM0),
    ((Real.sqrt (1 - p) : ℝ) : ℂ) •
      (BBPSSW.Distill.pauli .y ⊗ₖ (BBPSSW.Distill.pauli .z * measM1))]

/-- The (unnormalized) post-measurement states of the six branches (p. 11), labelled `ABA'B'`, times
their probabilities: `(p/4) ψ_0 ⊗ |00⟩⟨00|`, `(p/4) ψ_1 ⊗ |11⟩⟨11|`, `(p/4) ψ_1 ⊗ ψ_3`,
`(p/4) ψ_0 ⊗ ψ_2`, `((1−p)/2) ψ_2 ⊗ χ_+`, `((1−p)/2) ψ_3 ⊗ χ_−`. -/
def branchTarget (p : ℝ) : Fin 6 → Matrix Reg Reg ℂ :=
  ![((p / 4 : ℝ) : ℂ) • (proj (bell 0) ⊗ₖ proj (ket2 0 0)),
    ((p / 4 : ℝ) : ℂ) • (proj (bell 1) ⊗ₖ proj (ket2 1 1)),
    ((p / 4 : ℝ) : ℂ) • (proj (bell 1) ⊗ₖ proj (bell 3)),
    ((p / 4 : ℝ) : ℂ) • (proj (bell 0) ⊗ₖ proj (bell 2)),
    (((1 - p) / 2 : ℝ) : ℂ) • (proj (bell 2) ⊗ₖ proj chiPlus),
    (((1 - p) / 2 : ℝ) : ℂ) • (proj (bell 3) ⊗ₖ proj chiMinus)]

/-- The controlled-`σ_z` between `A` and `A'` (p. 11, "effectively a controlled-σz from A′ to A"): the
diagonal operator with entry `−1` exactly when `A = A' = 1`. -/
def czAA : Matrix Reg Reg ℂ :=
  Matrix.diagonal fun x => if x.1.1 = 1 ∧ x.2.1 = 1 then -1 else 1

/-- The untwisting operation `U_H` of Eq. (20), p. 11, with the left factor read as `czAA`:
`U_H = CZ_{A,A'} · ((|00⟩⟨00| + |11⟩⟨11|)_{AB} ⊗ V_1 + (|01⟩⟨01| + |10⟩⟨10|)_{AB} ⊗ V_2)`. -/
def untwistH (V1 V2 : Matrix Q2 Q2 ℂ) : Matrix Reg Reg ℂ :=
  czAA * twist (d := 2) (K := Q2) (fun ab => if ab.1 = ab.2 then V1 else V2)

/-- The state of Eq. (18), p. 11: `σ_{AB} = (1 − κ)(p ψ_0 + (1 − p) ψ_2) + κ I/4`. -/
def sigmaAB (p κ : ℝ) : Matrix Q2 Q2 ℂ :=
  ((1 - κ : ℝ) : ℂ) • (((p : ℝ) : ℂ) • proj (bell 0) + ((1 - p : ℝ) : ℂ) • proj (bell 2)) +
    ((κ / 4 : ℝ) : ℂ) • (1 : Matrix Q2 Q2 ℂ)

end PbitQKD


