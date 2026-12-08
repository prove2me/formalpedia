-- Prove2me | Definitions.hex_21.hex_80.Def_HarrowThesis_Tradeoffs_Entropy
-- name    : HarrowThesis_Tradeoffs_Entropy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T15:20:24.736639+00:00
-- url     : https://prove2.me/theorems/21806d15-b64c-5d70-9af7-7f592b9e5484
-- title:
--   Von Neumann entropy in bits and the conditional entropies, coherent informations and (conditional) mutual informations of the Chapter 4 states
-- statement:
--   The **Shannon entropy** of weights $\lambda$ is $H(\lambda)=\sum_i-\lambda_i\log\lambda_i$ and the **von Neumann entropy** of a state is $H(\rho)=-\operatorname{Tr}\rho\log\rho$, the Shannon entropy of its eigenvalues; logarithms are base 2 and $0\log0=0$ (p. 24).
--
--   The states of Chapter 4 live on a classical register $X$, Alice's output $P$ (the book's $A'$, or $A'E'$), Bob's system $B$ and an environment $E$, i.e. on the product $X\times(P\times(B\times E))$. For such a state $\sigma$, with $H(S)=H(\sigma^S)$ the entropy of the marginal on the subsystems $S$ (partial trace over the others):
--   - conditional coherent information $I(P\rangle BX)_\sigma=H(BX)-H(PBX)$;
--   - conditional entropy $H(P|X)_\sigma=H(PX)-H(X)$;
--   - conditional mutual informations $I(P;B|X)_\sigma=H(PX)+H(BX)-H(PBX)-H(X)$ and $I(P;E|X)_\sigma=H(PX)+H(EX)-H(PEX)-H(X)$;
--   - mutual information $I(X;BE)_\sigma=H(X)+H(BE)-H(XBE)$ (p. 24).
--
--   `moveEnv` regroups a state on $X\times((A'\times E')\times(B\times E))$ as a state on $X\times(A'\times(B\times(E'\times E)))$: Alice's output $A'E'$ is split and $E'$ is moved beside $E$, so that $I(A'\rangle BX)$, $I(A';B|X)$ and $I(A';EE'|X)$ are the quantities above with $P=A'$ and environment $E'E$.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, §1.1.2, p. 24 (entropic quantities, log base 2), used in §4.2, pp. 104–109

import Mathlib
import Definitions.hex_4e.hex_db.Def_HarrowThesis_Resources_opDist
import Definitions.hex_08.hex_3a.Def_HarrowThesis_UnitaryGates_Entropy

/-!
# Entropies in bits and the entropic quantities of Chapter 4 (Harrow, §1.1.2, §4.2)

Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, p. 24 (entropies, `log` base 2) and §4.2
(pp. 104–109). The states `σ` of Chapter 4 live on a classical register `X`, Alice's output `P`
(the book's `A′`, or `A′E′`), Bob's system `B` and the purifying environment `E`; they are
matrices on the **layout** `X × (P × (B × E))`. Every quantity below is a combination of
entropies of marginals of such a state.
-/

open scoped Matrix ComplexOrder

namespace HarrowThesis.Tradeoffs

section Layout

variable {X P B E : Type} [Fintype X] [Fintype P] [Fintype B] [Fintype E]

/-- Marginal `σ^X` of a state on `X × (P × (B × E))`. -/
def margX (σ : Matrix (X × (P × (B × E))) (X × (P × (B × E))) ℂ) : Matrix X X ℂ :=
  fun x x' => ∑ p, ∑ b, ∑ e, σ (x, (p, (b, e))) (x', (p, (b, e)))

/-- Marginal `σ^{XP}`. -/
def margXP (σ : Matrix (X × (P × (B × E))) (X × (P × (B × E))) ℂ) :
    Matrix (X × P) (X × P) ℂ :=
  fun i j => ∑ b, ∑ e, σ (i.1, (i.2, (b, e))) (j.1, (j.2, (b, e)))

/-- Marginal `σ^{XB}`. -/
def margXB (σ : Matrix (X × (P × (B × E))) (X × (P × (B × E))) ℂ) :
    Matrix (X × B) (X × B) ℂ :=
  fun i j => ∑ p, ∑ e, σ (i.1, (p, (i.2, e))) (j.1, (p, (j.2, e)))

/-- Marginal `σ^{XE}`. -/
def margXE (σ : Matrix (X × (P × (B × E))) (X × (P × (B × E))) ℂ) :
    Matrix (X × E) (X × E) ℂ :=
  fun i j => ∑ p, ∑ b, σ (i.1, (p, (b, i.2))) (j.1, (p, (b, j.2)))

/-- Marginal `σ^{XPB}`. -/
def margXPB (σ : Matrix (X × (P × (B × E))) (X × (P × (B × E))) ℂ) :
    Matrix (X × (P × B)) (X × (P × B)) ℂ :=
  fun i j => ∑ e, σ (i.1, (i.2.1, (i.2.2, e))) (j.1, (j.2.1, (j.2.2, e)))

/-- Marginal `σ^{XPE}`. -/
def margXPE (σ : Matrix (X × (P × (B × E))) (X × (P × (B × E))) ℂ) :
    Matrix (X × (P × E)) (X × (P × E)) ℂ :=
  fun i j => ∑ b, σ (i.1, (i.2.1, (b, i.2.2))) (j.1, (j.2.1, (b, j.2.2)))

/-- Marginal `σ^{BE}`. -/
def margBE (σ : Matrix (X × (P × (B × E))) (X × (P × (B × E))) ℂ) :
    Matrix (B × E) (B × E) ℂ :=
  fun i j => ∑ x, ∑ p, σ (x, (p, i)) (x, (p, j))

/-- Marginal `σ^{XBE}`. -/
def margXBE (σ : Matrix (X × (P × (B × E))) (X × (P × (B × E))) ℂ) :
    Matrix (X × (B × E)) (X × (B × E)) ℂ :=
  fun i j => ∑ p, σ (i.1, (p, i.2)) (j.1, (p, j.2))

variable [DecidableEq X] [DecidableEq P] [DecidableEq B] [DecidableEq E]

/-- **Conditional coherent information** `I(P⟩BX)_σ = H(BX)_σ − H(PBX)_σ` (p. 24:
`I(A⟩B) = H(B) − H(AB)`, here with `X` adjoined to Bob's side). -/
noncomputable def cohInfoBX (σ : Matrix (X × (P × (B × E))) (X × (P × (B × E))) ℂ) : ℝ :=
  HarrowThesis.UnitaryGates.vnEntropy (margXB σ) - HarrowThesis.UnitaryGates.vnEntropy (margXPB σ)

/-- **Conditional entropy** `H(P|X)_σ = H(PX)_σ − H(X)_σ` (p. 24). -/
noncomputable def condEntPX (σ : Matrix (X × (P × (B × E))) (X × (P × (B × E))) ℂ) : ℝ :=
  HarrowThesis.UnitaryGates.vnEntropy (margXP σ) - HarrowThesis.UnitaryGates.vnEntropy (margX σ)

/-- **Conditional mutual information** `I(P;B|X)_σ = H(PX) + H(BX) − H(PBX) − H(X)` (p. 24). -/
noncomputable def condMutInfoPB (σ : Matrix (X × (P × (B × E))) (X × (P × (B × E))) ℂ) : ℝ :=
  HarrowThesis.UnitaryGates.vnEntropy (margXP σ) + HarrowThesis.UnitaryGates.vnEntropy (margXB σ) - HarrowThesis.UnitaryGates.vnEntropy (margXPB σ) - HarrowThesis.UnitaryGates.vnEntropy (margX σ)

/-- **Conditional mutual information** `I(P;E|X)_σ = H(PX) + H(EX) − H(PEX) − H(X)` (p. 24). -/
noncomputable def condMutInfoPE (σ : Matrix (X × (P × (B × E))) (X × (P × (B × E))) ℂ) : ℝ :=
  HarrowThesis.UnitaryGates.vnEntropy (margXP σ) + HarrowThesis.UnitaryGates.vnEntropy (margXE σ) - HarrowThesis.UnitaryGates.vnEntropy (margXPE σ) - HarrowThesis.UnitaryGates.vnEntropy (margX σ)

/-- **Mutual information** `I(X;BE)_σ = H(X) + H(BE) − H(XBE)` (p. 24). -/
noncomputable def mutInfoXBE (σ : Matrix (X × (P × (B × E))) (X × (P × (B × E))) ℂ) : ℝ :=
  HarrowThesis.UnitaryGates.vnEntropy (margX σ) + HarrowThesis.UnitaryGates.vnEntropy (margBE σ) - HarrowThesis.UnitaryGates.vnEntropy (margXBE σ)

end Layout

/-- Regrouping `X × ((A′ × E′) × (B × E)) → X × (A′ × (B × (E′ × E)))`: Alice's output `A′E′`
is split, and `E′` is moved next to the environment `E`, so that the quantities of the layout
with `P = A′` and environment `E′E` can be read off (e.g. `I(A′; EE′|X)`, `I(A′⟩BX)`). -/
def moveEnv {X A' E' B E : Type}
    (σ : Matrix (X × ((A' × E') × (B × E))) (X × ((A' × E') × (B × E))) ℂ) :
    Matrix (X × (A' × (B × (E' × E)))) (X × (A' × (B × (E' × E)))) ℂ :=
  σ.submatrix (fun i => (i.1, ((i.2.1, i.2.2.2.1), (i.2.2.1, i.2.2.2.2))))
    (fun i => (i.1, ((i.2.1, i.2.2.2.1), (i.2.2.1, i.2.2.2.2))))

end HarrowThesis.Tradeoffs


