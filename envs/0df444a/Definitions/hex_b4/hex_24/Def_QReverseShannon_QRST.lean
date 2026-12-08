-- Prove2me | Definitions.hex_b4.hex_24.Def_QReverseShannon_QRST
-- name    : QReverseShannon_QRST
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:44:39.893892+00:00
-- url     : https://prove2.me/theorems/b4240c98-fb63-575b-a184-832307bfc7b5
-- title:
--   The five parts (a)-(e) of the Quantum Reverse Shannon Theorem as propositions, the resource classes of parts (d) and (e), and $V\circ\mathcal N_F^{\otimes n}$
-- statement:
--   For a channel with isometric extension $U$: **(a)** for every $\rho$, $\langle\mathcal N_F:\rho\rangle\le\tfrac12I(R;B)_\rho[q\to q]+\tfrac12I(E;B)_\rho[qq]$, conversely $\tfrac12I(R;B)_\rho[q\to q]+\tfrac12I(E;B)_\rho[qq]\le\langle\mathcal N_F:\rho\rangle$, and for $q,e\ge0$: $\langle\mathcal N_F:\rho\rangle\le q[q\to q]+e[qq]$ iff $q\ge\max\{\tfrac12I(R;B),H(B)-e\}$. **(b)** for $q,e\ge0$: $\langle\mathcal N:\rho\rangle\le q[q\to q]+e[qq]$ iff for every $\delta>0$ there are $n\ge1$ and an isometry $V:E^n\to E_AE_B$ with $q\ge\tfrac1n\cdot\tfrac12I(R^n;B^nE_B)_\Psi-\delta$ and $q+e\ge\tfrac1nH(B^nE_B)_\Psi-\delta$; and $q(e)=\inf\{q\ge0:\langle\mathcal N:\rho\rangle\le q[q\to q]+e[qq]\}$ equals $\liminf_n\inf_V\max\{\tfrac12I(R^n;B^nE_B)/n,H(B^nE_B)/n-e\}$. **(c)** $L=\lim_n\tfrac1n\min_VH(B^nE_B)$ exists, equals $\lim_n\tfrac1nE_P((\Psi^{RB})^{\otimes n})$, and $\langle\mathcal N:\rho\rangle\le q[q\to q]$ iff $q\ge L$. **(d)** for $\alpha=Q_1[q\to q]+Q_2[q\leftarrow q]+C_2[c\leftarrow c]+E[qq](+[\text{¤¤}])$ (nonnegative rates, $E$ possibly unlimited): $\langle\mathcal N_F\rangle\le\alpha$ iff there is $\beta$ in the same class (finite rates) with $\langle\mathcal N_F:\rho\rangle+\beta\le_{CL}\alpha$ for all $\rho$; $\langle\mathcal N_F\rangle\le Q_E[q\to q]+[\text{¤¤}]$; and for $C\ge0$, $\langle\mathcal N_F\rangle\le Q_E[q\to q]+C[c\leftarrow c]+(\max_\rho H(B)_\rho-Q_E)[qq]$ iff $C\ge\max_\rho H(B)_\rho-\min_\rho H(B|R)_\rho-C_E$. **(e)** for $\alpha$ a combination of ebits, $[\text{¤¤}]$ and forward/backward qubits: $\langle\mathcal N\rangle\le\alpha$ iff for every $\delta>0$ there are $n\ge1$, $\beta_n$ in the same class and an isometry $V_n:E^n\to E_AE_B$ with $\tfrac1n\langle V_n\circ\mathcal N_F^{\otimes n}\rangle+\beta_n\le_{CL}\alpha$ ($\delta$ does not occur in (29); the quantifier is kept as printed).
--
--   **Formalization Note.** $\tfrac1n\langle W\rangle$ is $\lceil k/n\rceil$ uses of $W$ in the $k$-block; $V\circ\mathcal N_F^{\otimes n}$ sends $E_A$ to Alice and $B^nE_B$ to Bob. $q(e)$ and the $\liminf$ are compared in `EReal`.
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Theorem 3, Eqs. (17)-(29), pp. 8-9

import Definitions.hex_c0.hex_ec.Def_QReverseShannon_Resources
import Definitions.hex_5b.hex_83.Def_QReverseShannon_Purification

/-!
# The five parts (a)-(e) of the Quantum Reverse Shannon Theorem, as propositions

Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Theorem 3, pp. 8-9. "Let N be a quantum
channel from A → B or equivalently an isometry from A → BE and `N_F` the feedback channel that
results from giving system E to Alice. If we are given an input density matrix `ρ^A` then entropic
quantities such as `I(R;B)` or `I(R;B)_ρ` refer to the state `Ψ^{RBE} = (I_R ⊗ N^{A→BE})(Φ_ρ^{RA})`."

(a) "`∀ρ ⟨N_F : ρ⟩ = (1/2) I(R;B)_ρ [q → q] + (1/2) I(E;B)_ρ [qq]` (17). … the qubit communication
rate necessary and sufficient for feedback simulation of a channel on a tensor power source using
ordinary entanglement at the rate e ebits per channel use is
`q_F(e) = max{(1/2) I(R;B), H(B) − e}` (18)."
(b) "`⟨N : ρ⟩ ≤ q[q → q] + e[qq]` (19), if and only if for all δ > 0 there exists an n > 0 and an
isometry `V : E^n → E_AE_B` such that `q ≥ (1/n)·(1/2) I(R^n; B^nE_B)_Ψ − δ` (20) and
`q + e ≥ (1/n) H(B^nE_B)_Ψ − δ` (21) … Thus the communication cost … is
`q(e) = liminf_{n→∞, ∃V} max{(1/2) I(R^n;B^nE_B)/n, H(B^nE_B)/n − e}` (23)."
(c) "`⟨N : ρ⟩ ≤ q[q → q]` (24), iff `q ≥ lim_{n→∞} (1/n) min_V H(B^nE_B)` … it is the regularized
entanglement of purification (EoP) `E_P^∞(Ψ^{RB}) = lim_{n→∞} (1/n) E_P((Ψ^{RB})^{⊗n})`."
(d) "For a communication resource α … comprising any combination of ebits, embezzling states
`[¤¤]`, backward cbits `[c ← c]`, and/or forward or backward quantum communication, `α ≥ ⟨N_F⟩` (25)
iff there exists a resource β such that for all ρ, `α ≥_CL ⟨N_F : ρ⟩ + β` (26). Specifically,
using embezzling states we have `⟨N_F⟩ ≤ Q_E(N)[q → q] + [¤¤]` (27) and when considering back
communication `⟨N_F⟩ ≤ Q_E(N)[q → q] + C[c ← c] + (max_ρ H(B)_ρ − Q_E(N))[qq]` (28) iff
`C ≥ max_ρ H(B)_ρ − min_ρ H(B|R)_ρ − C_E(N)`."
(e) "If α is a combination of ebits, embezzling states `[¤¤]` and forward and/or backward qubits,
then `α ≥ ⟨N⟩` iff for all δ > 0 there exists an n > 0, a resource `β_n` and an isometry
`V_n : E^n → E_AE_B` such that `α ≥_CL (1/n)⟨V_n ∘ N_F^{⊗n}⟩ + β_n` (29)."
-/

open Matrix Filter Topology WildeQIT

namespace QReverseShannon

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E]

/-- The standard source `q[q→q] + e[qq]`. -/
def qeSrc (q e : ℝ) : QSource := ⟨q, 0, 0, 0, e, false, false⟩

/-- The resource class of part (d): `Q₁[q→q] + Q₂[q←q] + C₂[c←c] + E[qq] (+ [¤¤])`, nonnegative rates,
`E` possibly unlimited; no forward cbits. -/
def QSource.InClassD (α : QSource) : Prop :=
  0 ≤ α.Q1 ∧ 0 ≤ α.Q2 ∧ α.C1 = 0 ∧ 0 ≤ α.C2 ∧ 0 ≤ α.E

/-- The resource class of part (e): `Q₁[q→q] + Q₂[q←q] + E[qq] (+ [¤¤])` (no cbits). -/
def QSource.InClassE (α : QSource) : Prop :=
  α.InClassD ∧ α.C2 = 0

/-- The class of part (d) for the resource β (finite rates). -/
def QStd.InClassD (β : QStd) : Prop :=
  0 ≤ β.Q1 ∧ 0 ≤ β.Q2 ∧ β.C1 = 0 ∧ 0 ≤ β.C2 ∧ 0 ≤ β.E

/-- The class of part (e) for the resource `β_n` (no cbits). -/
def QStd.InClassE (β : QStd) : Prop :=
  β.InClassD ∧ β.C2 = 0

/-- `V ∘ N_F^{⊗n} : A^n → E_A ⊗ (B^n ⊗ E_B)`, with `E_A` to Alice and `B^n E_B` to Bob. -/
def isoVN {EA EB : Type} [Fintype EB] (U : Matrix (B × E) A ℂ) (n : ℕ)
    (V : Matrix (EA × EB) (Fin n → E) ℂ) : Matrix (EA × ((Fin n → B) × EB)) (Fin n → A) ℂ :=
  Matrix.of fun y a => ∑ e : Fin n → E, V (y.1, y.2.2) e * isoPow U n (y.2.1, e) a

/-- **Theorem 3(a)**, Eqs. (17)-(18): for every input `ρ`, `⟨N_F : ρ⟩` reduces to
`(1/2) I(R;B)[q→q] + (1/2) I(E;B)[qq]` and conversely (resource equivalence), and for `q, e ≥ 0`,
`⟨N_F : ρ⟩ ≤ q[q→q] + e[qq]` iff `q ≥ max{(1/2) I(R;B), H(B) − e}`. -/
def QRST_a (U : Matrix (B × E) A ℂ) : Prop :=
  ∀ ρ : Matrix A A ℂ, IsDensityOperator ρ →
    QReduces (qeSrc (IRB U ρ / 2) (IEB U ρ / 2)) (relFTgt U ρ) false ∧
    RelFReduces U ρ (stdTgt ⟨IRB U ρ / 2, 0, 0, 0, IEB U ρ / 2, false⟩) ∧
    ∀ q e : ℝ, 0 ≤ q → 0 ≤ e →
      (QReduces (qeSrc q e) (relFTgt U ρ) false ↔
        max (IRB U ρ / 2) (HB U ρ - e) ≤ q)

/-- **Theorem 3(b)**, Eqs. (19)-(23): for `q, e ≥ 0`, `⟨N : ρ⟩ ≤ q[q→q] + e[qq]` iff for every `δ > 0`
there are `n ≥ 1` and an isometry `V : E^n → E_A E_B` with (20)-(21); and the cost
`q(e) = inf{q ≥ 0 : ⟨N : ρ⟩ ≤ q[q→q] + e[qq]}` equals the `lim inf` of Eq. (23) (in `EReal`). -/
def QRST_b (U : Matrix (B × E) A ℂ) : Prop :=
  ∀ ρ : Matrix A A ℂ, IsDensityOperator ρ →
    (∀ q e : ℝ, 0 ≤ q → 0 ≤ e →
      (QReduces (qeSrc q e) (relTgt U ρ) false ↔
        ∀ δ > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∃ (EA EB : Type) (_ : Fintype EA) (_ : DecidableEq EA)
          (_ : Fintype EB) (_ : DecidableEq EB) (V : Matrix (EA × EB) (Fin n → E) ℂ),
          IsIsometry V ∧ (1 / (n : ℝ)) * ((1 / 2) * mutInfV U ρ n V) - δ ≤ q ∧
            (1 / (n : ℝ)) * entBV U ρ n V - δ ≤ q + e)) ∧
    ∀ e : ℝ, 0 ≤ e →
      ((sInf {q : ℝ | 0 ≤ q ∧ QReduces (qeSrc q e) (relTgt U ρ) false} : ℝ) : EReal) =
        Filter.liminf (fun n : ℕ => ((costTerm U ρ e n : ℝ) : EReal)) atTop

/-- **Theorem 3(c)**, Eq. (24): the limit `L = lim (1/n) min_V H(B^n E_B)` exists, equals the
regularized entanglement of purification `lim (1/n) E_P((Ψ^{RB})^{⊗n})`, and
`⟨N : ρ⟩ ≤ q[q→q]` iff `q ≥ L` (`q ≥ 0`). -/
def QRST_c (U : Matrix (B × E) A ℂ) : Prop :=
  ∀ ρ : Matrix A A ℂ, IsDensityOperator ρ →
    ∃ L : ℝ, Tendsto (fun n : ℕ => minEntBV U ρ n / n) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => EoP (stRBPow U ρ n) / n) atTop (𝓝 L) ∧
      ∀ q : ℝ, 0 ≤ q → (QReduces (qeSrc q 0) (relTgt U ρ) false ↔ L ≤ q)

/-- **Theorem 3(d)**, Eqs. (25)-(28). -/
def QRST_d (U : Matrix (B × E) A ℂ) : Prop :=
  (∀ α : QSource, α.InClassD →
    (QReduces α (chanFTgt U) false ↔
      ∃ β : QStd, β.InClassD ∧ ∀ ρ : Matrix A A ℂ, IsDensityOperator ρ →
        QReduces α (tgtAdd (relFTgt U ρ) (stdTgt β)) true)) ∧
  QReduces ⟨QE U, 0, 0, 0, 0, false, true⟩ (chanFTgt U) false ∧
  ∀ C : ℝ, 0 ≤ C →
    (QReduces ⟨QE U, 0, 0, C, maxHB U - QE U, false, false⟩ (chanFTgt U) false ↔
      maxHB U - minHBgR U - CE U ≤ C)

/-- **Theorem 3(e)**, Eq. (29). The quantifier `∀ δ > 0` is kept as printed; `δ` does not occur in
(29). -/
def QRST_e (U : Matrix (B × E) A ℂ) : Prop :=
  ∀ α : QSource, α.InClassE →
    (QReduces α (chanTgt U) false ↔
      ∀ δ > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∃ β : QStd, β.InClassE ∧
        ∃ (EA EB : Type) (_ : Fintype EA) (_ : DecidableEq EA) (_ : Fintype EB) (_ : DecidableEq EB)
          (V : Matrix (EA × EB) (Fin n → E) ℂ), IsIsometry V ∧
          QReduces α (tgtAdd (scaledIsoTgt (1 / (n : ℝ)) (isoVN U n V)) (stdTgt β)) true)

end QReverseShannon


