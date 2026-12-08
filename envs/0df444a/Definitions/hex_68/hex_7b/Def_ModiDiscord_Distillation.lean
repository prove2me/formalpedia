-- Prove2me | Definitions.hex_68.hex_7b.Def_ModiDiscord_Distillation
-- name    : ModiDiscord_Distillation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:57.643794+00:00
-- url     : https://prove2.me/theorems/687b2a18-a908-55e9-8c2a-f4413b15d53b
-- title:
--   Distillable entanglement $E_D$ (two-way LOCC), premeasurement (Sec. V.B.2), and CNOT activation $\tilde\rho_{A:A'}$ (Sec. V.B.3)
-- statement:
--   * **Distillable entanglement** $E_D(\rho_{X:Y})$: the supremum (in `EReal`) of the rates $r\ge0$ for which there are finite-round two-way LOCC maps $\Lambda_n$ (the published `FiniteLOCC`) taking $\rho^{\otimes n}$ to $m_n$ ebits, $|\Phi_{m}\rangle=2^{-m/2}\sum_i|ii\rangle$, with fidelity $\langle\Phi_{m_n}|\Lambda_n(\rho^{\otimes n})|\Phi_{m_n}\rangle\to1$ and $m_n/n\to r$. The tensor power is the published `MadhokDiscord.tensorPow`, relabelled by `Fin`.
--   * **Premeasurement** (Sec. V.B.2): $\tilde\rho_{ABE}=U_{BE}(\rho_{AB}\otimes|e_0\rangle\langle e_0|)U_{BE}^\dagger$, with the cut $AB:E$.
--   * **$n$-qubit local unitaries** $U=U_1\otimes\cdots\otimes U_n$, the **CNOTs** $|x\rangle_A|y\rangle_{A'}\mapsto|x\rangle_A|y\oplus x\rangle_{A'}$ from qubit $i$ of $A$ to qubit $i$ of $A'$, and the **activated state** $\tilde\rho_{A:A'}=\mathrm{CNOT}^{\otimes n}((U\rho_AU^\dagger)\otimes|0\dots0\rangle\langle0\dots0|)\mathrm{CNOT}^{\otimes n\dagger}$ (Sec. V.B.3).
--
--   **Formalization Note** $E_D$ is the standard operational definition (the paper uses it without defining it); the supremum is in `EReal`, so it is never a junk value of an unbounded real supremum. Maximally entangled states of $m$ ebits are locally equivalent to $m$ singlets.
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, p. 31 (E_D, premeasurement); Sec. V.B.3, p. 32

import Definitions.hex_8f.hex_9b.Def_ModiDiscord_Multipartite
import Definitions.hex_b7.hex_3a.Def_QAlgorithms_Papers_Independent_Information100_P21

open scoped ComplexConjugate Kronecker Matrix
open Filter Topology

namespace ModiDiscord

/-!
# Distillable entanglement, premeasurement, entanglement activation

Modi et al., arXiv:1112.6238v3: `E_D` and `E_R`, premeasurement `U_BE`, Eqs. (91)-(93), p. 31;
activation by CNOTs, Sec. V.B.3, Eq. (96), p. 32.
-/

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- `ρ^{⊗n}` of the cut `X^n : Y^n` (the published `MadhokDiscord.tensorPow`) with each side
relabelled by `Fin` of its cardinality, so that LOCC protocols on `Fin a × Fin b` act on it. -/
noncomputable def tensorPowFin (ρ : Matrix (X × Y) (X × Y) ℂ) (n : ℕ) :
    Matrix (Fin (Fintype.card (Fin n → X)) × Fin (Fintype.card (Fin n → Y)))
      (Fin (Fintype.card (Fin n → X)) × Fin (Fintype.card (Fin n → Y))) ℂ :=
  Matrix.reindex ((Fintype.equivFin (Fin n → X)).prodCongr (Fintype.equivFin (Fin n → Y)))
    ((Fintype.equivFin (Fin n → X)).prodCongr (Fintype.equivFin (Fin n → Y)))
    (MadhokDiscord.tensorPow ρ n)

/-- The maximally entangled state of `m` ebits, `|Φ_m⟩ = 2^{−m/2} Σ_i |i⟩|i⟩` on
`Fin (2^m) × Fin (2^m)` (locally equivalent to `m` singlets). -/
noncomputable def maxEntVec (m : ℕ) : Fin (2 ^ m) × Fin (2 ^ m) → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℂ) else 0

/-- `r` is an **achievable distillation rate** for `ρ_XY`: for every `n` a finite-round two-way
LOCC map `Λ_n` (the published `…Information100.P21.FiniteLOCC`: local Kraus instruments with
classical communication, any number of rounds) takes `ρ^{⊗n}` to `m_n` ebits with fidelity
`⟨Φ_{m_n}|Λ_n(ρ^{⊗n})|Φ_{m_n}⟩ → 1` and `m_n/n → r`. -/
def IsAchievableDistRate (ρ : Matrix (X × Y) (X × Y) ℂ) (r : ℝ) : Prop :=
  ∃ (m : ℕ → ℕ) (Λ : (n : ℕ) → QAlgorithms.Superop
      (Fin (Fintype.card (Fin n → X)) × Fin (Fintype.card (Fin n → Y)))
      (Fin (2 ^ m n) × Fin (2 ^ m n))),
    (∀ n, QAlgorithms.Papers.Independent.Information100.P21.FiniteLOCC (Λ n)) ∧
    Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 r) ∧
    Tendsto (fun n : ℕ =>
      (star (maxEntVec (m n)) ⬝ᵥ (Λ n (tensorPowFin ρ n) *ᵥ maxEntVec (m n))).re) atTop (𝓝 1)

/-- **Distillable entanglement** `E_D(ρ_{X:Y})` (p. 31): the supremum of the achievable rates under
two-way LOCC, in `EReal` (a complete lattice: no junk value of an unbounded real supremum). -/
noncomputable def distillableEnt (ρ : Matrix (X × Y) (X × Y) ℂ) : EReal :=
  ⨆ (r : ℝ) (_ : 0 ≤ r ∧ IsAchievableDistRate ρ r), (r : EReal)

/-- **Premeasurement**, Sec. V.B.2, p. 31: `ρ̃_ABE = U_BE (ρ_AB ⊗ |e₀⟩⟨e₀|) U_BE†`, the unitary
`U` acting on `B ⊗ E` (and trivially on `A`), the state indexed `((a, b), e)` so that the cut is
`AB : E`. -/
noncomputable def premeasured {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E]
    (ρ : Matrix (A × B) (A × B) ℂ) (U : Matrix (B × E) (B × E) ℂ) (e₀ : E) :
    Matrix ((A × B) × E) ((A × B) × E) ℂ :=
  let V : Matrix ((A × B) × E) ((A × B) × E) ℂ :=
    Matrix.of fun p q => if p.1.1 = q.1.1 then U (p.1.2, p.2) (q.1.2, q.2) else 0
  V * (ρ ⊗ₖ QAlgorithms.pureDensity (QAlgorithms.ket e₀)) * Vᴴ

/-- **Local unitary on `n` qubits** `U = U_1 ⊗ ⋯ ⊗ U_n` (Sec. V.B.3, p. 32). -/
def localUnitaryProd {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i, U i (x i) (y i)

/-- **The `n` CNOTs** from qubit `i` of `A` (control) to qubit `i` of `A'` (target):
`|x⟩_A |y⟩_A' ↦ |x⟩_A |y ⊕ x⟩_A'` (Sec. V.B.3, p. 32). -/
def cnotAll (n : ℕ) :
    Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0

/-- **Activated state** `ρ̃_{A:A'} = CNOT^{⊗n} ((U ρ_A U†) ⊗ |0…0⟩⟨0…0|_{A'}) CNOT^{⊗n}†`
(Sec. V.B.3, p. 32), with the local unitaries `U = ⊗_i U_i` applied to the `n`-qubit `ρ_A`. -/
def activated {n : ℕ} (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ :=
  cnotAll n *
    ((localUnitaryProd U * ρ * (localUnitaryProd U)ᴴ) ⊗ₖ
      (Matrix.of fun x y : Fin n → Fin 2 => if x = 0 ∧ y = 0 then (1 : ℂ) else 0)) *
    (cnotAll n)ᴴ

end ModiDiscord


