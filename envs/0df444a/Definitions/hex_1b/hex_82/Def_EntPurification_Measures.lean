-- Prove2me | Definitions.hex_1b.hex_82.Def_EntPurification_Measures
-- name    : EntPurification_Measures
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:00.557468+00:00
-- url     : https://prove2.me/theorems/1b829beb-70c0-5e73-aca0-59f5969395ef
-- title:
--   Entanglement of purification $E_p$ (Definition 1), standard purification and $\mu_{BB'}$, entanglement of formation, $I_q$, $I_c$, $\chi$, $C_A$, $C_B$, $C_1$
-- statement:
--   * **Entanglement of purification** (Definition 1, Eq. (4)): $E_p(\rho)=\inf\{S(\mathrm{Tr}_{AA'}|\psi\rangle\langle\psi|)\}$ over all finite purifying systems $A'=\mathrm{Fin}\,a$, $B'=\mathrm{Fin}\,b$ ($a,b$ arbitrary) and unit vectors $\psi\in H_{AA'}\otimes H_{BB'}$ with $\mathrm{Tr}_{A'B'}|\psi\rangle\langle\psi|=\rho$.
--   * **Standard purification** (Eq. (5)) $|\psi_s\rangle=\sum_k\sqrt{\lambda_k}|\psi_k\rangle_{AB}|0\rangle_{A'}|k\rangle_{B'}$ from the eigen-decomposition of $\rho$ (eigenvalue index $A\times B$), also embedded in $A'=\mathrm{Fin}(a+1)$, $B'=(A\times B)\sqcup\mathrm{Fin}\,b$; $\mu_{BB'}(\rho)=\mathrm{Tr}_{AA'}|\psi_s\rangle\langle\psi_s|$ (Eq. (8)); $(I_{AB}\otimes U_{A'B'})\psi$.
--   * **Entanglement of formation** [8]: $E_f(\rho)=\inf\sum_jp_jE(\phi_j)$ over finite decompositions $\rho=\sum_jp_j|\phi_j\rangle\langle\phi_j|$ into unit vectors.
--   * **Quantum mutual information** (Eq. (20)) $I_q(\rho)=S(\rho_A)+S(\rho_B)-S(\rho_{AB})$.
--   * **Classical mutual information** (Eq. (21)) $I_c(\rho)=\sup H(p_A)+H(p_B)-H(p_{AB})$ over local POVMs with finitely many outcomes, $p_{AB}(x,y)=\mathrm{Tr}((M_x\otimes N_y)\rho)$.
--   * **Holevo quantity** (Eq. (40)) $\chi(\{q_i,\rho_i\})=S(\sum_iq_i\rho_i)-\sum_iq_iS(\rho_i)$.
--   * **Induced Holevo informations** (Eq. (36)): $C_A(\rho)=\sup_{M_A}\chi(\{p_i,\rho_i^B\})$ with $p_i=\mathrm{Tr}((M_i\otimes1)\rho)$, $\rho_i^B=\mathrm{Tr}_A((M_i\otimes1)\rho)/p_i$ (outcomes with $p_i=0$ contribute nothing); $C_B$ with Bob measuring.
--   * **One-shot capacity** (Eq. (39)) $C_1(\Lambda)=\sup\chi(\{q_i,\Lambda(\rho_i)\})$ over finite ensembles of density matrices.
--
--   **Formalization Note** The paper's min/max are infima/suprema (attainment is Lemma 1 for $E_p$ and is not used elsewhere). Each infimum is over a set of entropies, bounded below by 0 and nonempty for a density matrix; each supremum is over a nonempty set bounded above by a multiple of $\log_2$ of the dimension. On a matrix that is not a density matrix the values are junk, and every statement assumes a density matrix. $C_1$ is defined for any linear map (the paper applies it to channels).
-- source:
--   arXiv:quant-ph/0202044v3, Definition 1 and Eqs. (4)-(5), (8), (20)-(21), (36), (39)-(40), pp. 2-3, 5, 8

import Mathlib
import Definitions.hex_31.hex_54.Def_EntPurification_Basic

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3: the correlation measures of the paper.

* Definition 1, Eqs. (4)-(5), p. 2: the entanglement of purification `Ep`, the standard
  purification `|ψ_s⟩` and `µ_{BB'}(ρ)` (Eq. (8), p. 3).
* The entanglement of formation `Ef` of [8] (Eq. (2), p. 2; used in Eq. (9)).
* Eqs. (20)-(21), p. 5: the quantum mutual information `Iq` and the classical mutual information
  `Ic` of a state.
* Eqs. (36), (39), (40), p. 8: the induced Holevo informations `C_A`, `C_B`, the Holevo quantity
  `χ` and the one-shot classical capacity `C₁`.

Every `min`/`max` of the paper is an infimum/supremum here (attainment, where the paper asserts
it, is a separate statement: Lemma 1). Each infimum is over a set of entropies, which is bounded
below by `0`; each supremum is over a set bounded above by a multiple of `log₂` of the dimension.
For a density matrix each set is nonempty.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace EntPurification

open WildeQIT

/-! ### Entanglement of purification (Definition 1) -/

/-- `Tr_{A'B'} X` for an operator on `(A ⊗ A') ⊗ (B ⊗ B')` (Alice holds `A A'`, Bob `B B'`). -/
def tracePrimes {A A' B B' : Type} [Fintype A'] [Fintype B']
    (X : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun xy xy' => ∑ a', ∑ b', X ((xy.1, a'), (xy.2, b')) ((xy'.1, a'), (xy'.2, b'))

/-- `ψ ∈ H_{AA'} ⊗ H_{BB'}` is a purification of `ρ`: a unit vector with
`Tr_{A'B'} |ψ⟩⟨ψ| = ρ`. -/
def IsPurification {A A' B B' : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype B']
    (ρ : Matrix (A × B) (A × B) ℂ) (ψ : (A × A') × (B × B') → ℂ) : Prop :=
  IsUnitVec ψ ∧ tracePrimes (proj ψ) = ρ

/-- **Definition 1 (Eq. (4), p. 2).** The entanglement of purification
`Ep(ρ) = inf { E(ψ) = S(Tr_{AA'} |ψ⟩⟨ψ|) : ψ ∈ H_{AA'} ⊗ H_{BB'}, Tr_{A'B'} |ψ⟩⟨ψ| = ρ }`,
the infimum over **all** finite purifying systems `A' = Fin a`, `B' = Fin b` (`a, b : ℕ`
arbitrary) and all purifications on them. (The paper writes `min`; attainment is Lemma 1.) -/
noncomputable def Ep {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {s : ℝ | ∃ (a b : ℕ) (ψ : (A × Fin a) × (B × Fin b) → ℂ),
    IsPurification ρ ψ ∧ s = entanglement ψ}

/-- The standard purification (Eq. (5), p. 2) with the trivial factor `|0⟩_{A'}` omitted:
`|ψ_s⟩ = ∑ₖ √λₖ |ψₖ⟩_{AB} |k⟩_{B'}` for the eigen-decomposition `ρ = ∑ₖ λₖ |ψₖ⟩⟨ψₖ|` of the
Hermitian matrix `ρ`; `B'` is indexed by the eigenvalue index `A × B`
(`d_{B'} = d_{AB}`, zero eigenvalues included). -/
noncomputable def stdPurif {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (h : ρ.IsHermitian) : (A × B) × (A × B) → ℂ :=
  fun p => ((Real.sqrt (h.eigenvalues p.2) : ℝ) : ℂ) * h.eigenvectorBasis p.2 p.1

/-- **Eq. (8), p. 3.** `µ_{BB'}(ρ) = Tr_{AA'} |ψ_s⟩⟨ψ_s|`, an operator on `B ⊗ B'` with
`B' = A × B` the eigenvalue index of `ρ`. -/
noncomputable def muBB {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (h : ρ.IsHermitian) :
    Matrix (B × (A × B)) (B × (A × B)) ℂ :=
  Matrix.of fun yk yk' =>
    ∑ x, stdPurif h ((x, yk.1), yk.2) * star (stdPurif h ((x, yk'.1), yk'.2))

/-- The standard purification (Eq. (5)) embedded in the purifying space `A' = Fin (a+1)`,
`B' = (A × B) ⊕ Fin b`: `|ψ_s⟩ = ∑ₖ √λₖ |ψₖ⟩_{AB} |0⟩_{A'} |k⟩_{B'}` (the extra `a` states
of `A'` and the extra `b` states of `B'` carry no amplitude). -/
noncomputable def stdPurifEmb {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {ρ : Matrix (A × B) (A × B) ℂ} (h : ρ.IsHermitian) (a b : ℕ) :
    (A × Fin (a + 1)) × (B × ((A × B) ⊕ Fin b)) → ℂ :=
  fun p => if p.1.2 = 0 then
      Sum.elim (fun k => stdPurif h ((p.1.1, p.2.1), k)) (fun _ => 0) p.2.2
    else 0

/-- `(I_{AB} ⊗ U_{A'B'}) ψ` for an operator `U` on `A' ⊗ B'`. -/
def applyPrimes {A A' B B' : Type} [Fintype A'] [Fintype B']
    (U : Matrix (A' × B') (A' × B') ℂ) (ψ : (A × A') × (B × B') → ℂ) :
    (A × A') × (B × B') → ℂ :=
  fun p => ∑ a', ∑ b', U (p.1.2, p.2.2) (a', b') * ψ ((p.1.1, a'), (p.2.1, b'))

/-! ### Entanglement of formation -/

/-- The entanglement of formation of [8] (used in Eqs. (2), (9)):
`Ef(ρ) = inf { ∑ⱼ pⱼ E(φⱼ) : ρ = ∑ⱼ pⱼ |φⱼ⟩⟨φⱼ| }` over finite decompositions into unit
vectors `φⱼ` with weights `pⱼ ≥ 0`. -/
noncomputable def Ef {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {s : ℝ | ∃ (k : ℕ) (p : Fin k → ℝ) (φ : Fin k → A × B → ℂ),
    (∀ j, 0 ≤ p j) ∧ (∀ j, IsUnitVec (φ j)) ∧ ρ = ∑ j, ((p j : ℝ) : ℂ) • proj (φ j) ∧
    s = ∑ j, p j * entanglement (φ j)}

/-! ### Mutual informations (Eqs. (20)-(21)) -/

/-- **Eq. (20), p. 5.** Quantum mutual information `Iq(ρ) = S(ρ_A) + S(ρ_B) − S(ρ_{AB})`. -/
noncomputable def Iq {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  S (margA ρ) + S (margB ρ) - S ρ

/-- Classical mutual information `H(p_A) + H(p_B) − H(p_{AB})` of a joint distribution. -/
noncomputable def classicalMI {X Y : Type} [Fintype X] [Fintype Y] (p : X × Y → ℝ) : ℝ :=
  shannon (fun x => ∑ y, p (x, y)) + shannon (fun y => ∑ x, p (x, y)) - shannon p

/-- Joint outcome distribution `p(x, y) = Tr((M_x ⊗ N_y) ρ)` of local measurements. -/
noncomputable def jointProb {A B X Y : Type} [Fintype A] [Fintype B]
    (M : X → Matrix A A ℂ) (N : Y → Matrix B B ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    X × Y → ℝ :=
  fun xy => ((M xy.1 ⊗ₖ N xy.2) * ρ).trace.re

/-- **Eq. (21), p. 5.** Classical mutual information of a state,
`Ic(ρ) = sup_{M_A, M_B} H(p_A) + H(p_B) − H(p_{AB})` over local POVMs with finitely many
outcomes (outcome sets `Fin k`, `Fin l`). -/
noncomputable def Ic {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sSup {v : ℝ | ∃ (k l : ℕ) (M : Fin k → Matrix A A ℂ) (N : Fin l → Matrix B B ℂ),
    IsPOVM M ∧ IsPOVM N ∧ v = classicalMI (jointProb M N ρ)}

/-! ### Holevo quantities (Eqs. (36), (39), (40)) -/

/-- **Eq. (40), p. 8.** Holevo quantity `χ({qᵢ, ρᵢ}) = S(∑ᵢ qᵢ ρᵢ) − ∑ᵢ qᵢ S(ρᵢ)`. -/
noncomputable def holevo {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]
    (q : I → ℝ) (ρs : I → Matrix X X ℂ) : ℝ :=
  S (∑ i, ((q i : ℝ) : ℂ) • ρs i) - ∑ i, q i * S (ρs i)

/-- **Eq. (36), p. 8 (Alice measures).** `C_A(ρ) = sup_{M_A} S(∑ᵢ pᵢ ρᵢ^B) − ∑ᵢ pᵢ S(ρᵢ^B)`,
over Alice's finite-outcome POVMs `{Mᵢ}`, with `pᵢ = Tr((Mᵢ ⊗ 1) ρ)` and Bob's conditional state
`ρᵢ^B = Tr_A((Mᵢ ⊗ 1) ρ) / pᵢ` (an outcome with `pᵢ = 0` contributes nothing). -/
noncomputable def CA {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sSup {v : ℝ | ∃ (k : ℕ) (M : Fin k → Matrix A A ℂ), IsPOVM M ∧
    v = holevo (fun i => (margB ((M i ⊗ₖ (1 : Matrix B B ℂ)) * ρ)).trace.re)
      (fun i => ((margB ((M i ⊗ₖ (1 : Matrix B B ℂ)) * ρ)).trace.re⁻¹ : ℂ) •
        margB ((M i ⊗ₖ (1 : Matrix B B ℂ)) * ρ))}

/-- **Eq. (36), p. 8 (Bob measures).** `C_B(ρ)`: Bob's finite-outcome POVMs `{Nᵢ}`,
`pᵢ = Tr((1 ⊗ Nᵢ) ρ)`, Alice's conditional states `ρᵢ^A = Tr_B((1 ⊗ Nᵢ) ρ) / pᵢ`. -/
noncomputable def CB {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sSup {v : ℝ | ∃ (k : ℕ) (N : Fin k → Matrix B B ℂ), IsPOVM N ∧
    v = holevo (fun i => (margA (((1 : Matrix A A ℂ) ⊗ₖ N i) * ρ)).trace.re)
      (fun i => ((margA (((1 : Matrix A A ℂ) ⊗ₖ N i) * ρ)).trace.re⁻¹ : ℂ) •
        margA (((1 : Matrix A A ℂ) ⊗ₖ N i) * ρ))}

/-- **Eq. (39), p. 8.** One-shot classical capacity `C₁(Λ) = sup_{{qᵢ, ρᵢ}} χ({qᵢ, Λ(ρᵢ)})`
over finite ensembles of density matrices. Defined for any map `Λ` on matrices (the paper
applies it to channels). -/
noncomputable def C1 {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Λ : Matrix X X ℂ → Matrix Y Y ℂ) : ℝ :=
  sSup {v : ℝ | ∃ (k : ℕ) (q : Fin k → ℝ) (ρs : Fin k → Matrix X X ℂ),
    IsProbVec q ∧ (∀ i, IsDensityOperator (ρs i)) ∧ v = holevo q (fun i => Λ (ρs i))}

end EntPurification


