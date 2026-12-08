-- Prove2me | Definitions.hex_cf.hex_9b.Def_QMA2QuantumSep_QueryModel
-- name    : QMA2QuantumSep_QueryModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:59:03.525756+00:00
-- url     : https://prove2.me/theorems/cf9bb3bc-0361-58f7-a834-179f3d73e398
-- title:
--   QMA and QMA(2) query verifiers for $\mathsf{AES}_D$, acceptance probability, acceptance operator $M_P$ and $\lambda(P)=\lambda_{\max}(M_P)$
-- statement:
--   In the query model only queries to $U_P$ count (footnote 4).
--
--   - A **query verifier** with witness register $\mathbb C^{\mathcal W}$, oracle dimension $D$ and $q$ queries has a workspace $(\mathbb C^2\otimes\mathbb C^D\otimes\mathbb C^D)\otimes\mathbb C^{W+1}$ (any $W$) started in a fixed basis state $|0\rangle$, unitaries $V_0,\dots,V_q$ on witness $\otimes$ workspace, and an accepting projector $\Pi_{\mathrm{acc}}$. With oracle $U_P$ acting on the oracle register, $W_P=V_qU_PV_{q-1}\cdots U_PV_0$ and $\Pr[V^{U_P}\text{ accepts }\rho]=\operatorname{tr}(\Pi_{\mathrm{acc}}W_P(\rho\otimes|0\rangle\langle0|)W_P^\dagger)$.
--   - The **acceptance operator** on the witness register is $M_P=(I\otimes\langle0|)W_P^\dagger\Pi_{\mathrm{acc}}W_P(I\otimes|0\rangle)$, so that the acceptance probability is $\operatorname{tr}(M_P\rho)$; $\lambda(P)=\lambda_{\max}(M_P)$.
--   - A **QMA query verifier** has an $m$-qubit witness register; a **QMA(2) query verifier** has witness register $\mathbb C^{D_1}\otimes\mathbb C^{D_2}$ and receives product witnesses $\rho_1\otimes\rho_2$.
--   - A QMA verifier **decides $\mathsf{AES}_D$ with completeness $c$ and soundness $s$** if every $P\in Y_D$ has a witness state accepted with probability $\ge c$ and, for every $P\in N_D$, every witness state is accepted with probability $\le s$. For QMA(2) the same with product witnesses $\rho_1\otimes\rho_2$.
--
--   **Formalization Note** The unitaries are a sequence of which $V_0,\dots,V_q$ are used. Querying $U_P$ on another register is a swap inside the adjacent $V_i$, a fixed basis state is $|0\rangle$ up to relabelling, and a two-outcome POVM is a projective measurement on a larger workspace. $\lambda(P)$ is written as the supremum of $\operatorname{Re}\langle v|M_P|v\rangle$ over unit $v$, the largest eigenvalue of the Hermitian $M_P$. Witness states are density matrices.
-- source:
--   Bostanci et al., arXiv:2609.02865v1, footnote 4, p. 8; §5.1–5.2, pp. 14–15; Lemma 6.1, p. 17; Lemma B.1, p. 24

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_15.hex_21.Def_QMA2QuantumSep_AES

set_option autoImplicit false

open Matrix

/-!
QMA and QMA(2) verifiers in the query model for `AES_D`, their acceptance probability, the acceptance
operator `M_P` and `λ(P) = λ_max(M_P)` (arXiv:2609.02865v1, footnote 4, p. 8; §5.1–5.2, pp. 14–15;
§6, p. 17). Computational efficiency is ignored: only the queries to `U_P` are counted.
-/

namespace QMA2QuantumSep

/-- The workspace of a query verifier with oracle dimension `D` and extra workspace `ℂ^{W+1}`: the
oracle register `ℂ² ⊗ ℂ^D ⊗ ℂ^D` (on which `U_P` acts) and `ℂ^{W+1}`. -/
abbrev Work (D W : ℕ) : Type := (Bool × (Fin D × Fin D)) × Fin (W + 1)

/-- A query verifier with witness register `ℂ^Wit`, oracle dimension `D` and `q` queries
(p. 15; footnote 4, p. 8): a workspace `Work D W` (any `W`) started in a fixed basis state `init`
(the `|0⟩` of the workspace), unitaries `V_0, …, V_q` on witness ⊗ workspace interleaved with `q`
applications of `U_P` to the oracle register, then the two-outcome projective measurement
`{Π_acc, I − Π_acc}`.

**Formalization Note** The unitaries are a sequence `V : ℕ → _`; only `V 0, …, V q` are used. The
oracle register is a fixed part of the workspace; querying `U_P` on another register is the same as
swapping registers inside the adjacent `V_i`. A fixed basis state `init` of the workspace is the
paper's `|0⟩` up to relabelling. A general two-outcome measurement is reduced to a projective one by
enlarging `W` (Naimark). -/
structure QVerifier (Wit : Type) [Fintype Wit] [DecidableEq Wit] (D q : ℕ) where
  /-- Extra workspace dimension `W + 1`. -/
  W : ℕ
  /-- The initial basis state `|0⟩` of the workspace. -/
  init : Work D W
  /-- The unitaries `V_0, …, V_q` (entries beyond `q` unused). -/
  V : ℕ → Matrix (Wit × Work D W) (Wit × Work D W) ℂ
  V_unitary : ∀ i, V i ∈ Matrix.unitaryGroup (Wit × Work D W) ℂ
  /-- The accepting projector `Π_acc`. -/
  acc : Matrix (Wit × Work D W) (Wit × Work D W) ℂ
  acc_proj : acc.IsHermitian ∧ acc * acc = acc

namespace QVerifier

variable {Wit : Type} [Fintype Wit] [DecidableEq Wit] {D q : ℕ}

/-- `U_P` acting on the oracle register: `I_Wit ⊗ U_P ⊗ I_{W+1}`. -/
noncomputable def oracleExt (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    Matrix (Wit × Work D A.W) (Wit × Work D A.W) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix Wit Wit ℂ)
    (Matrix.kroneckerMap (· * ·) (oracleU P) (1 : Matrix (Fin (A.W + 1)) (Fin (A.W + 1)) ℂ))

/-- The partial products `V_k U_P V_{k−1} ⋯ U_P V_0`. -/
noncomputable def evolTo (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    ℕ → Matrix (Wit × Work D A.W) (Wit × Work D A.W) ℂ
  | 0 => A.V 0
  | k + 1 => A.V (k + 1) * A.oracleExt P * evolTo A P k

/-- The verifier's unitary `W_P = V_q U_P V_{q−1} ⋯ U_P V_0` (`q` queries). -/
noncomputable def evol (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    Matrix (Wit × Work D A.W) (Wit × Work D A.W) ℂ :=
  A.evolTo P q

/-- `Pr[V^{U_P} accepts ρ] = tr(Π_acc W_P (ρ ⊗ |0⟩⟨0|) W_P†)` for a witness state `ρ`. -/
noncomputable def acceptProb (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (ρ : Matrix Wit Wit ℂ) : ℝ :=
  (A.acc * A.evol P *
      Matrix.kroneckerMap (· * ·) ρ (Matrix.single A.init A.init (1 : ℂ)) *
      (A.evol P)ᴴ).trace.re

/-- The acceptance operator `M_P` on the witness register (p. 15):
`M_P = (I ⊗ ⟨0|) W_P† Π_acc W_P (I ⊗ |0⟩)`, so that `Pr[V^{U_P} accepts ρ] = tr(M_P ρ)`. -/
noncomputable def acceptOp (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    Matrix Wit Wit ℂ :=
  fun a b => ((A.evol P)ᴴ * A.acc * A.evol P) (a, A.init) (b, A.init)

/-- The maximum acceptance probability `λ(P) = λ_max(M_P)` (p. 15).

**Formalization Note** Written as the supremum of the Rayleigh quotient `⟨v| M_P |v⟩` over unit
vectors `v` of the witness space; `M_P` is Hermitian (positive semidefinite), so this is its largest
eigenvalue. -/
noncomputable def maxAccept (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    ℝ :=
  sSup {r : ℝ | ∃ v : Wit → ℂ, IsUnitVec v ∧ r = (star v ⬝ᵥ (A.acceptOp P).mulVec v).re}

end QVerifier

/-- A QMA query verifier with an `m`-qubit witness, oracle dimension `D` and `q` queries to `U_P`
(p. 15): the witness register is `(ℂ²)^{⊗m}`, indexed by `Fin m → Bool`. -/
abbrev QMAQueryVerifier (D m q : ℕ) : Type := QVerifier (Fin m → Bool) D q

/-- A QMA(2) query verifier with two witness registers `ℂ^{D₁}`, `ℂ^{D₂}`, oracle dimension `D` and
`q` queries to `U_P` (pp. 14, 17, 24): the witness register is `ℂ^{D₁} ⊗ ℂ^{D₂}`. -/
abbrev QMA2QueryVerifier (D D₁ D₂ q : ℕ) : Type := QVerifier (Fin D₁ × Fin D₂) D q

/-- A QMA query verifier decides `AES_D = (Y_D, N_D)` (for the fixed product projector `ψ ⊗ ϕ`)
with completeness `c` and soundness `s`: every `P ∈ Y_D` has a witness state accepted with probability
`≥ c`, and for every `P ∈ N_D` every witness state is accepted with probability `≤ s`. Nothing is
required on other `P` (promise problem). -/
def DecidesAES {Wit : Type} [Fintype Wit] [DecidableEq Wit] {D q : ℕ} (A : QVerifier Wit D q)
    (ψ ϕ : Fin D → ℂ) (c s : ℝ) : Prop :=
  (∀ P ∈ yesAES ψ ϕ, ∃ ρ : Matrix Wit Wit ℂ, WildeQIT.IsDensityOperator ρ ∧ c ≤ A.acceptProb P ρ) ∧
  (∀ P ∈ noAES D, ∀ ρ : Matrix Wit Wit ℂ, WildeQIT.IsDensityOperator ρ → A.acceptProb P ρ ≤ s)

/-- A QMA(2) query verifier decides `AES_D` with completeness `c` and soundness `s` on unentangled
witnesses: every `P ∈ Y_D` has a product witness `ρ₁ ⊗ ρ₂` accepted with probability `≥ c`, and for
every `P ∈ N_D` every product witness `ρ₁ ⊗ ρ₂` is accepted with probability `≤ s`. -/
def DecidesAES2 {D D₁ D₂ q : ℕ} (A : QMA2QueryVerifier D D₁ D₂ q) (ψ ϕ : Fin D → ℂ) (c s : ℝ) :
    Prop :=
  (∀ P ∈ yesAES ψ ϕ, ∃ ρ₁ : Matrix (Fin D₁) (Fin D₁) ℂ, ∃ ρ₂ : Matrix (Fin D₂) (Fin D₂) ℂ,
      WildeQIT.IsDensityOperator ρ₁ ∧ WildeQIT.IsDensityOperator ρ₂ ∧
      c ≤ A.acceptProb P (Matrix.kroneckerMap (· * ·) ρ₁ ρ₂)) ∧
  (∀ P ∈ noAES D, ∀ ρ₁ : Matrix (Fin D₁) (Fin D₁) ℂ, ∀ ρ₂ : Matrix (Fin D₂) (Fin D₂) ℂ,
      WildeQIT.IsDensityOperator ρ₁ → WildeQIT.IsDensityOperator ρ₂ →
      A.acceptProb P (Matrix.kroneckerMap (· * ·) ρ₁ ρ₂) ≤ s)

end QMA2QuantumSep


