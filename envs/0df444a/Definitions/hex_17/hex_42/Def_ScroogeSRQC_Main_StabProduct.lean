-- Prove2me | Definitions.hex_17.hex_42.Def_ScroogeSRQC_Main_StabProduct
-- name    : ScroogeSRQC_Main_StabProduct
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:36.279504+00:00
-- url     : https://prove2.me/theorems/1742505b-586c-5b84-947b-605b47563e5c
-- title:
--   Product stabilizer states, the observable (C22), output mutual information, and the groups $R$, $T$, $H(\Phi)$, $H(\phi)$ of Claim 2
-- statement:
--   1. The register is $[n]=A\sqcup B$ with $n_A=|A|$, $n_B=|B|$, and $\rho=\rho_A\otimes\rho_B$.
--   2. The observable of Eq. (C22) on two copies is $O=2^{n_A}\sum_{x\in\{0,1\}^{n_A}}|x\rangle\langle x|\otimes I^{\otimes n_B}\otimes|x\rangle\langle x|\otimes I^{\otimes n_B}$.
--   3. $I(A;B)$ is the mutual information, in bits, of the computational-basis output distribution of a state (Eq. (C29)).
--   4. **Claim 2 setting (PDF p. 38).** $A=A_1A_2$ and $B=B_1B_2$, with $A_1,B_1$ the first $k_A,k_B$ qubits; $U,V$ are Clifford unitaries on $A,B$; $|\Phi\rangle=|0^{k_A}\rangle_{A_1}|0^{k_B}\rangle_{B_1}|\phi\rangle_{A_2B_2}$;
--   $$R=\pm(U^\dagger\otimes V^\dagger)\{I,Z\}^{\otimes n}(U\otimes V),\qquad T=\{P\in\pm\{I,X,Y,Z\}^{\otimes n-k_A-k_B}:Z(w)\otimes P\in R\text{ for some }w\};$$
--   $S(\cdot)$ is the stabilizer group, $S_A,S_B$ (resp. $S_{A_2},S_{B_2}$) its subgroups local on $A,B$ (resp. $A_2,B_2$), and
--   $$H(\Phi)=S_R(\Phi)/(S^R_A(\Phi)S^R_B(\Phi)),\qquad H(\phi)=S_T(\phi)/(S^T_{A_2}(\phi)S^T_{B_2}(\phi)),$$
--   with $S_R=S\cap R$, $S_T=S\cap T$ and likewise for the local subgroups.
--
--   **Formalization Note** $[n]=A\sqcup B$ is the disjoint union of two registers. The order of a quotient group $G/N$ is written $|G|/|N|$ (Lagrange), a rational number; $N=S^R_AS^R_B$ is the set of products.
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix C 1, PDF pp. 35–38: Eqs. (C22), (C29), (C32)–(C34), H(Φ), H(φ)

import Mathlib
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer

/-!
# Product stabilizer states, the observable (C22), and the groups of Claim 2

Liu, McGinley, Schuster, Gosset, arXiv:2608.12255v1, Appendix C 1 (PDF pp. 35–39):
`ρ = ρ_A ⊗ ρ_B` on `[n] = A ⊔ B` (the register `QA ⊕ QB`), the observable (C22), the mutual
information `I(A;B)` of a computational-basis output distribution, and for Claim 2 the qubit
order `A = A1 A2`, `B = B1 B2` (`A1`, `B1` the first `k_A`, `k_B` qubits), the state
`|Φ⟩ = |0^{k_A}⟩|0^{k_B}⟩|φ⟩`, the sets `R` (C32)–(C33) and `T` (C34) and the quotients
`H(Φ) = S_R(Φ)/(S^R_A(Φ) S^R_B(Φ))`, `H(φ) = S_T(φ)/(S^T_{A2}(φ) S^T_{B2}(φ))` (PDF p. 38).
-/

noncomputable section

namespace ScroogeSRQC.Main

open Matrix

/-! ## Product states and the registers `A ⊔ B` -/

/-- The tensor product `M_A ⊗ M_B` of operators on `QA` and `QB`, on the register `QA ⊕ QB`. -/
def tensorOp {QA QB : Type} (MA : Matrix (QA → Bool) (QA → Bool) ℂ)
    (MB : Matrix (QB → Bool) (QB → Bool) ℂ) : Matrix ((QA ⊕ QB) → Bool) ((QA ⊕ QB) → Bool) ℂ :=
  fun x y => MA (fun q => x (Sum.inl q)) (fun q => y (Sum.inl q)) *
    MB (fun q => x (Sum.inr q)) (fun q => y (Sum.inr q))

/-- The qubits of `A` (left summand) inside `QA ⊕ QB`. -/
def leftPart (QA QB : Type) : Set (QA ⊕ QB) := Set.range Sum.inl

/-- The qubits of `A`, as a finset. -/
def leftFin (QA QB : Type) [Fintype QA] [Fintype QB] : Finset (QA ⊕ QB) :=
  Finset.univ.filter (fun q => q.isLeft)

/-- The qubits of `B`, as a finset. -/
def rightFin (QA QB : Type) [Fintype QA] [Fintype QB] : Finset (QA ⊕ QB) :=
  Finset.univ.filter (fun q => q.isRight)

/-- The observable (C22) on two copies of `QA ⊕ QB` (PDF p. 36):
`O = 2^{n_A} Σ_{x ∈ {0,1}^{n_A}} |x⟩⟨x| ⊗ I^{⊗n_B} ⊗ |x⟩⟨x| ⊗ I^{⊗n_B}`. -/
def obsC22 (QA QB : Type) [Fintype QA] [DecidableEq QA] [Fintype QB] [DecidableEq QB] :
    Matrix (Fin 2 → (QA ⊕ QB) → Bool) (Fin 2 → (QA ⊕ QB) → Bool) ℂ :=
  fun a b => if a = b ∧ (fun q => a 0 (Sum.inl q)) = (fun q => a 1 (Sum.inl q)) then
    (2 : ℂ) ^ Fintype.card QA else 0

/-- The mutual information `I(A; B)` (in bits) of the computational-basis output distribution
`P^σ(x) = ⟨x|σ|x⟩` of the state `σ` on `QA ⊕ QB` (PDF p. 37, Eq. (C29)). -/
def outputMI {QA QB : Type} [Fintype QA] [DecidableEq QA] [Fintype QB] [DecidableEq QB]
    (St : Matrix ((QA ⊕ QB) → Bool) ((QA ⊕ QB) → Bool) ℂ) : ℝ :=
  mutualInfo (outDist St) (leftFin QA QB) (rightFin QA QB)

/-! ## The setting of Claim 2 (PDF p. 38) -/

/-- A signed Pauli on the register `Q` that acts as the identity off `S` ("local on `S`"). -/
def IsLocalPauli {Q : Type} [Fintype Q] [DecidableEq Q] (S : Set Q)
    (M : Matrix (Q → Bool) (Q → Bool) ℂ) : Prop :=
  ∃ s σ, M = signedPauli s σ ∧ ∀ q, q ∉ S → σ q = 0

/-- The register of Claim 2: `A = A1 ⊔ A2` with `|A1| = k_A`, `|A2| = n_A - k_A = l_A`, and
`B = B1 ⊔ B2` with `|B1| = k_B`, `|B2| = l_B`. -/
abbrev Reg2 (kA lA kB lB : ℕ) := (Fin kA ⊕ Fin lA) ⊕ (Fin kB ⊕ Fin lB)

/-- The restriction of an assignment of `Reg2` to `A1 B1`. -/
def partA1B1 {kA lA kB lB : ℕ} (x : Reg2 kA lA kB lB → Bool) : (Fin kA ⊕ Fin kB) → Bool :=
  fun q => match q with
    | Sum.inl i => x (Sum.inl (Sum.inl i))
    | Sum.inr j => x (Sum.inr (Sum.inl j))

/-- The restriction of an assignment of `Reg2` to `A2 B2` (the support of `φ`). -/
def partA2B2 {kA lA kB lB : ℕ} (x : Reg2 kA lA kB lB → Bool) : (Fin lA ⊕ Fin lB) → Bool :=
  fun q => match q with
    | Sum.inl i => x (Sum.inl (Sum.inr i))
    | Sum.inr j => x (Sum.inr (Sum.inr j))

/-- `|Φ⟩ = |0^{k_A}⟩_{A1} ⊗ |0^{k_B}⟩_{B1} ⊗ |φ⟩_{A2 B2}`. -/
def phiState {kA lA kB lB : ℕ} (φ : ((Fin lA ⊕ Fin lB) → Bool) → ℂ) :
    (Reg2 kA lA kB lB → Bool) → ℂ :=
  fun x => if partA1B1 x = (fun _ => false) then φ (partA2B2 x) else 0

/-- The operator `M₁ ⊗ M₂` with `M₁` on `A1 B1` and `M₂` on `A2 B2`. -/
def tensorA1B1 {kA lA kB lB : ℕ} (M1 : Matrix ((Fin kA ⊕ Fin kB) → Bool) ((Fin kA ⊕ Fin kB) → Bool) ℂ)
    (M2 : Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ) :
    Matrix (Reg2 kA lA kB lB → Bool) (Reg2 kA lA kB lB → Bool) ℂ :=
  fun x y => M1 (partA1B1 x) (partA1B1 y) * M2 (partA2B2 x) (partA2B2 y)

/-- The set `R = ±(U† ⊗ V†){I, Z}^{⊗n}(U ⊗ V)` (Eq. (C32)). -/
def setR {kA lA kB lB : ℕ} (U : Matrix ((Fin kA ⊕ Fin lA) → Bool) ((Fin kA ⊕ Fin lA) → Bool) ℂ)
    (V : Matrix ((Fin kB ⊕ Fin lB) → Bool) ((Fin kB ⊕ Fin lB) → Bool) ℂ) :
    Set (Matrix (Reg2 kA lA kB lB → Bool) (Reg2 kA lA kB lB → Bool) ℂ) :=
  {M | ∃ s z, M = (tensorOp U V)ᴴ * zPauli s z * tensorOp U V}

/-- The set `T` of Eq. (C34): signed Paulis `P` on `A2 B2` with `Z(w) ⊗ P ∈ R` for some
`w ∈ {0,1}^{k_A + k_B}`. -/
def setT {kA lA kB lB : ℕ} (U : Matrix ((Fin kA ⊕ Fin lA) → Bool) ((Fin kA ⊕ Fin lA) → Bool) ℂ)
    (V : Matrix ((Fin kB ⊕ Fin lB) → Bool) ((Fin kB ⊕ Fin lB) → Bool) ℂ) :
    Set (Matrix ((Fin lA ⊕ Fin lB) → Bool) ((Fin lA ⊕ Fin lB) → Bool) ℂ) :=
  {P | IsSignedPauli P ∧ ∃ w, tensorA1B1 (zPauli false w) P ∈ setR U V}

/-- The order `|G/N| = |G|/|N|` of the quotient of a finite group `G` by a subgroup `N`
(Lagrange), for sets of operators. -/
def quotOrder {ι : Type} (G N : Set (Matrix ι ι ℂ)) : ℚ := (G.ncard : ℚ) / (N.ncard : ℚ)

/-- The product set `N₁ N₂ = {n₁ n₂}`. -/
def setMul {ι : Type} [Fintype ι] [DecidableEq ι] (N1 N2 : Set (Matrix ι ι ℂ)) :
    Set (Matrix ι ι ℂ) :=
  Set.image2 (· * ·) N1 N2

/-- `|H(Φ)|` with `H(Φ) = S_R(Φ)/(S^R_A(Φ) S^R_B(Φ))`, `S_R(Φ) = S(Φ) ∩ R`,
`S^R_A(Φ) = S_A(Φ) ∩ R`, `S^R_B(Φ) = S_B(Φ) ∩ R` (PDF p. 38). -/
def orderHPhi {kA lA kB lB : ℕ}
    (U : Matrix ((Fin kA ⊕ Fin lA) → Bool) ((Fin kA ⊕ Fin lA) → Bool) ℂ)
    (V : Matrix ((Fin kB ⊕ Fin lB) → Bool) ((Fin kB ⊕ Fin lB) → Bool) ℂ)
    (φ : ((Fin lA ⊕ Fin lB) → Bool) → ℂ) : ℚ :=
  let SR := stabGroup (phiState (kA := kA) (kB := kB) φ) ∩ setR U V
  quotOrder SR (setMul {M ∈ SR | IsLocalPauli (Set.range Sum.inl) M}
    {M ∈ SR | IsLocalPauli (Set.range Sum.inr) M})

/-- `|H(φ)|` with `H(φ) = S_T(φ)/(S^T_{A2}(φ) S^T_{B2}(φ))`, `S_T(φ) = S(φ) ∩ T` (PDF p. 38). -/
def orderHphi {kA lA kB lB : ℕ}
    (U : Matrix ((Fin kA ⊕ Fin lA) → Bool) ((Fin kA ⊕ Fin lA) → Bool) ℂ)
    (V : Matrix ((Fin kB ⊕ Fin lB) → Bool) ((Fin kB ⊕ Fin lB) → Bool) ℂ)
    (φ : ((Fin lA ⊕ Fin lB) → Bool) → ℂ) : ℚ :=
  let ST := stabGroup φ ∩ setT U V
  quotOrder ST (setMul {M ∈ ST | IsLocalPauli (Set.range Sum.inl) M}
    {M ∈ ST | IsLocalPauli (Set.range Sum.inr) M})

end ScroogeSRQC.Main


