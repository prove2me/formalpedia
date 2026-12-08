-- Prove2me | Definitions.hex_5b.hex_83.Def_QReverseShannon_Purification
-- name    : QReverseShannon_Purification
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:10.976485+00:00
-- url     : https://prove2.me/theorems/5b83926c-710c-5af0-8641-e151299830d1
-- title:
--   The split environment $V:E^n\to E_AE_B$, $I(R^n;B^nE_B)_\Psi$, $H(B^nE_B)_\Psi$, the cost terms of Eq. (23), $\min_VH(B^nE_B)$ and the entanglement of purification
-- statement:
--   For an isometry $V:E^n\to E_A\otimes E_B$ (any finite $E_A,E_B$), $|\Psi\rangle=(I_{R^n}\otimes V\circ\mathcal N_F^{\otimes n})|\Phi_\rho\rangle^{\otimes n}$ (Eq. (22)); $I(R^n;B^nE_B)_\Psi=H(R^n)+H(B^nE_B)-H(R^nB^nE_B)$; the $n$-th cost term $\inf_V\max\{\tfrac12I(R^n;B^nE_B)/n,\ H(B^nE_B)/n-e\}$ of Eq. (23); $\min_VH(B^nE_B)$; and the entanglement of purification $E_P(\sigma^{XY})=\min H(YY')$ over pure states on $XX'YY'$ that purify $\sigma$ [75], with $(\Psi^{RB})^{\otimes n}$ regrouped by party.
--
--   **Formalization Note.** The paper does not bound $\dim E_A$, $\dim E_B$, so its minima over $V$ are infima over all finite $E_A$, $E_B$ and isometries; the sets are nonempty and bounded below by $0$.
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Theorem 3(b)-(c), Eqs. (20)-(24), pp. 8-9

import Definitions.hex_de.hex_1c.Def_QReverseShannon_Quantum

/-!
# The split environment `V : E^n → E_A E_B`, the cost function `q(e)`, and the regularized
# entanglement of purification

Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Theorem 3(b)-(c), pp. 8-9:

"(b) … `⟨N : ρ⟩ ≤ q[q→q] + e[qq]` (19) if and only if for all δ > 0 there exists an n > 0 and an
isometry `V : E^n → E_A E_B` such that `q ≥ (1/n)·(1/2) I(R^n; B^nE_B)_Ψ − δ` (20) and
`q + e ≥ (1/n) H(B^nE_B)_Ψ − δ` (21) where `|Ψ⟩^{R^nB^nE_AE_B} := V^{E^n→E_AE_B} N_F^{⊗n}|Φ_ρ⟩^{⊗n}`
(22). Thus the communication cost … is given by
`q(e) = liminf_{n→∞, ∃V : E^n→E_A,E_B} max{(1/2) I(R^n;B^nE_B)/n, H(B^nE_B)/n − e}` (23).
(c) … `⟨N : ρ⟩ ≤ q[q→q]` (24), iff `q ≥ lim_{n→∞} (1/n) min_V H(B^nE_B)`, where the minimum is over
isometries `V : E^n → E_AE_B`. The latter is … the regularized entanglement of purification (EoP)
[75] `E_P^∞(Ψ^{RB}) = lim_{n→∞} (1/n) E_P((Ψ^{RB})^{⊗n})` of the channel's Choi-Jamiołkowski state Ψ."

`E_A`, `E_B` range over all finite systems (the paper does not bound their dimension), so the
paper's minima over `V` are infima over all finite `E_A`, `E_B` and isometries `V`.
-/

open Matrix

namespace QReverseShannon

open WildeQIT

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E]

/-- `|Ψ⟩ = (I_{R^n} ⊗ V ∘ N_F^{⊗n}) |Φ_ρ⟩^{⊗n}` (Eq. (22)), indexed by `(R^n × (B^n × E_B)) × E_A`
with `R = A`. -/
noncomputable def psiV {EA EB : Type} [Fintype EA] [Fintype EB] (U : Matrix (B × E) A ℂ)
    (ρ : Matrix A A ℂ) (n : ℕ) (V : Matrix (EA × EB) (Fin n → E) ℂ) :
    ((Fin n → A) × ((Fin n → B) × EB)) × EA → ℂ :=
  fun p => ∑ a : Fin n → A, ∑ e : Fin n → E,
    V (p.2, p.1.2.2) e * isoPow U n (p.1.2.1, e) a * purifPow ρ n (p.1.1, a)

/-- `Ψ^{R^n B^n E_B}`. -/
noncomputable def psiV_RBEB {EA EB : Type} [Fintype EA] [Fintype EB] [DecidableEq EB]
    (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) (n : ℕ) (V : Matrix (EA × EB) (Fin n → E) ℂ) :=
  margL (psiV U ρ n V)

/-- `I(R^n; B^n E_B)_Ψ = H(R^n) + H(B^n E_B) − H(R^n B^n E_B)`. -/
noncomputable def mutInfV {EA EB : Type} [Fintype EA] [Fintype EB] [DecidableEq EB]
    (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) (n : ℕ) (V : Matrix (EA × EB) (Fin n → E) ℂ) : ℝ :=
  H (partialTraceRight (psiV_RBEB U ρ n V)) + H (partialTraceLeft (psiV_RBEB U ρ n V)) -
    H (psiV_RBEB U ρ n V)

/-- `H(B^n E_B)_Ψ`. -/
noncomputable def entBV {EA EB : Type} [Fintype EA] [Fintype EB] [DecidableEq EB]
    (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) (n : ℕ) (V : Matrix (EA × EB) (Fin n → E) ℂ) : ℝ :=
  H (partialTraceLeft (psiV_RBEB U ρ n V))

/-- The `n`-th term of Eq. (23): `inf_V max{(1/2) I(R^n;B^nE_B)/n, H(B^nE_B)/n − e}` over all finite
`E_A`, `E_B` and isometries `V : E^n → E_A E_B` (nonnegative, so the infimum is finite). -/
noncomputable def costTerm (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) (e : ℝ) (n : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ (EA EB : Type) (_ : Fintype EA) (_ : DecidableEq EA) (_ : Fintype EB)
    (_ : DecidableEq EB) (V : Matrix (EA × EB) (Fin n → E) ℂ), IsIsometry V ∧
      x = max ((1 / 2) * mutInfV U ρ n V / n) (entBV U ρ n V / n - e)}

/-- `min_V H(B^n E_B)_Ψ` over all finite `E_A`, `E_B` and isometries `V : E^n → E_A E_B`. -/
noncomputable def minEntBV (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) (n : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ (EA EB : Type) (_ : Fintype EA) (_ : DecidableEq EA) (_ : Fintype EB)
    (_ : DecidableEq EB) (V : Matrix (EA × EB) (Fin n → E) ℂ), IsIsometry V ∧ x = entBV U ρ n V}

/-- **Entanglement of purification** [75] of a state `σ` on `X ⊗ Y`:
`E_P(σ) = min H(Y Y')` over all pure states `ψ` on `(X X') ⊗ (Y Y')` (finite `X'`, `Y'`) with
`Tr_{X'Y'} ψ = σ` (equivalently `H(XX')`, the two being equal for a pure state). -/
noncomputable def EoP {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (σ : Matrix (X × Y) (X × Y) ℂ) : ℝ :=
  sInf {h : ℝ | ∃ (X' Y' : Type) (_ : Fintype X') (_ : DecidableEq X') (_ : Fintype Y')
    (_ : DecidableEq Y') (ψ : (X × X') × (Y × Y') → ℂ), IsUnitVec ψ ∧
      (Matrix.of fun xy xy' : X × Y => ∑ a : X', ∑ b : Y',
        ψ ((xy.1, a), (xy.2, b)) * star (ψ ((xy'.1, a), (xy'.2, b))) : Matrix (X × Y) (X × Y) ℂ) = σ ∧
      h = H (margR ψ)}

/-- `(Ψ^{RB})^{⊗n}` on `R^n ⊗ B^n`, regrouped by party. -/
noncomputable def stRBPow (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) (n : ℕ) :
    Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ :=
  Matrix.reindex (Equiv.arrowProdEquivProdArrow _ _ _) (Equiv.arrowProdEquivProdArrow _ _ _)
    (matPow (stRB U ρ) n)

end QReverseShannon


