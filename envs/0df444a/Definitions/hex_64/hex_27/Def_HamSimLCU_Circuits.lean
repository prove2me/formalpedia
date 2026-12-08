-- Prove2me | Definitions.hex_64.hex_27.Def_HamSimLCU_Circuits
-- name    : HamSimLCU_Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:20.62132+00:00
-- url     : https://prove2.me/theorems/64277733-e19b-50ff-b2da-ad9b2da24c81
-- title:
--   The Lemma 2 circuit, Theorem 3's recursive linear-combination protocol with $P_+$, $P_-$, and Figure 3 circuits
-- statement:
--   Registers are (ancilla) $\times$ (system); ancillas start in $|0\rangle$; the system operator of outcome $a$ is $(\langle a|\otimes1)W(|0\rangle\otimes1)$ and its probability on a unit $\psi$ is the squared norm of its image (Born rule, deferred measurement).
--
--   * **Lemma 2 circuit** (Eq. (2), Fig. 1, p. 2): $V_\kappa=\begin{pmatrix}\sqrt{\kappa/(\kappa+1)}&-1/\sqrt{\kappa+1}\\1/\sqrt{\kappa+1}&\sqrt{\kappa/(\kappa+1)}\end{pmatrix}$ and $W=(V_\kappa^\dagger\otimes1)(|0\rangle\langle0|\otimes U_a+|1\rangle\langle1|\otimes U_b)(V_\kappa\otimes1)$.
--   * **Addition tree** (p. 3): for positive weights $w_1,\dots,w_p$ the sum $(((U_1+U_2)+U_3)+\cdots)$ is built by $p-1$ Lemma-2 circuits; step $i$ has $U_a$ = the tree of the first $i$ terms, $U_b=1\otimes U_{i+1}$, $\kappa=(w_1+\cdots+w_i)/w_{i+1}$ and its own ancilla qubit.
--   * **Theorem 3 protocol** for $V=\sum_qC_qU_q$ (p. 3): the positive terms (increasing index) form the tree $A$ with weights $C_q$ (Eq. (7)), the negative ones the tree $B$ with weights $|C_q|$ (Eq. (8)), then a Lemma-2 circuit with $\kappa=\Sigma_+/\Sigma_-$, $U_a=A$, $U_b=-B$ on a subtraction qubit. If only one sign occurs there is no subtraction and the subtraction qubit stays idle.
--   * $P_+$: probability that some addition qubit reads $1$; $P_-$: probability that all addition qubits read $0$ and the subtraction qubit reads $1$.
--   * **Figure 3** (pp. 15-16): ancilla $\mathbb C^{k+1}$, $W=(B\otimes1)(\sum_m|m\rangle\langle m|\otimes U_m)(A\otimes1)$; success is outcome $0$.
--
--   **Formalization Note** The protocol is stated as one unitary with deferred measurement, as in the paper's proof; its ancilla register is $\mathbb C^2\otimes(\mathbb C^2)^{\otimes(p-1)}\otimes(\mathbb C^2)^{\otimes(n-1)}$ for $p$ positive and $n$ negative coefficients.
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Lemma 2 proof (Eqs. (2)-(3), Fig. 1, p. 2), Theorem 3 proof (Eqs. (7)-(8), p. 3), Figure 3 and Eqs. (A2)-(A3) (pp. 15-16)

import Mathlib
import Definitions.hex_85.hex_45.Def_HamSimLCU_MultiProduct

/-!
# The circuits of Lemma 2, Theorem 3 and Figure 3

Childs, Wiebe, arXiv:1202.5822v1: the one-ancilla circuit of Lemma 2 (Eqs. (2)-(3), Fig. 1, p. 2),
the recursive linear-combination protocol of Theorem 3 (Eqs. (7)-(8) and the proof, p. 3) and the
circuits of the form of Figure 3 (Eqs. (A2)-(A3), pp. 15-16).

Registers: an ancilla register with basis `α` and a system with basis `σ` form the space `α × σ`
(ancilla first). Every ancilla starts in `|0⟩`. `block W a b` is the system operator
`(⟨a| ⊗ 1) W (|b⟩ ⊗ 1)`; with deferred measurement, a circuit `W` run on `|0⟩|ψ⟩` gives ancilla
outcome `a` with probability `‖block W a 0 ψ‖²` (Born rule) and leaves the system in
`block W a 0 ψ` up to normalization.

* `Vk κ = [[√(κ/(κ+1)), −1/√(κ+1)], [1/√(κ+1), √(κ/(κ+1))]]` (Eq. (2)).
* `ctrlPair Ua Ub = |0⟩⟨0| ⊗ Ua + |1⟩⟨1| ⊗ Ub` (zero-controlled `Ua`, controlled `Ub`).
* `lemma2Circuit κ Ua Ub = (Vκ† ⊗ 1)(|0⟩⟨0| ⊗ Ua + |1⟩⟨1| ⊗ Ub)(Vκ ⊗ 1)` (Fig. 1); outcome `0`
  applies `(κUa + Ub)/(κ+1)`, outcome `1` applies `√κ/(κ+1) (Ub − Ua)` (Eq. (3)).
* `addTree j w U`, for positive weights `w_1, …, w_{j+1}`, implements `∑_q w_q U_q / ∑_q w_q` on
  outcome `0…0` by recursive pairwise additions `(((U_1 + U_2) + U_3) + ⋯)` (p. 3): step `i` is a
  Lemma-2 circuit with `Ua` the circuit of the first `i` terms, `Ub = 1 ⊗ U_{i+1}` and
  `κ = (w_1 + ⋯ + w_i)/w_{i+1}`, on a fresh ancilla qubit; `j` ancilla qubits in all.
  `addTreeN p` is the tree for `p` terms on `p − 1` ancillas (the zero matrix for `p = 0`).
* `lcuProtocol C U` is Theorem 3's protocol for `V = ∑_q C_q U_q`: the positive terms, in increasing
  index order, form the tree `A` (Eq. (7), weights `C_q`), the negative ones the tree `B` (Eq. (8),
  weights `|C_q|`), each on its own ancillas; then a Lemma-2 circuit with `κ = Σ₊/Σ₋`,
  `Ua = A` and `Ub = −B` on a subtraction qubit. If only one sign occurs there is no subtraction
  step and the subtraction qubit stays idle (`V ∝ A`, resp. `V ∝ −B`). Its ancilla register is
  `LcuAnc C = Fin 2 × ((Fin (p−1) → Fin 2) × (Fin (n−1) → Fin 2))` (subtraction qubit, addition
  qubits of `A`, addition qubits of `B`; `p`, `n` the numbers of positive and negative `C_q`).
* `addFailProb W ψ`: probability that some addition qubit reads `1` (`P₊`);
  `subFailProb W ψ`: probability that all addition qubits read `0` and the subtraction qubit
  reads `1` (`P₋`).
* `selectU U = ∑_m |m⟩⟨m| ⊗ U_m` and `fig3Circuit A B U = (B ⊗ 1) selectU (A ⊗ 1)` on an ancilla
  `ℂ^{k+1}` (Figure 3); `fig3SuccessProb` is the probability of outcome `0`.
-/

namespace HamSimLCU

open Matrix

/-- The system operator `(⟨a| ⊗ 1) W (|b⟩ ⊗ 1)` of an operator on `ancilla × system`. -/
def block {α σ : Type*} (W : Matrix (α × σ) (α × σ) ℂ) (a b : α) : Matrix σ σ ℂ :=
  fun i j => W (a, i) (b, j)

/-- The ancilla rotation `V_κ` of Eq. (2). -/
noncomputable def Vk (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt (κ / (κ + 1)) : ℝ) : ℂ), ((-1 / Real.sqrt (κ + 1) : ℝ) : ℂ);
     ((1 / Real.sqrt (κ + 1) : ℝ) : ℂ), ((Real.sqrt (κ / (κ + 1)) : ℝ) : ℂ)]

section circuits

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `|0⟩⟨0| ⊗ Ua + |1⟩⟨1| ⊗ Ub`: a zero-controlled `Ua` and a controlled `Ub`. -/
def ctrlPair (Ua Ub : Matrix σ σ ℂ) : Matrix (Fin 2 × σ) (Fin 2 × σ) ℂ :=
  Matrix.kroneckerMap (· * ·) (Matrix.single 0 0 1) Ua +
    Matrix.kroneckerMap (· * ·) (Matrix.single 1 1 1) Ub

/-- The circuit of Lemma 2 (Fig. 1): `(V_κ† ⊗ 1)(|0⟩⟨0| ⊗ Ua + |1⟩⟨1| ⊗ Ub)(V_κ ⊗ 1)`. -/
noncomputable def lemma2Circuit (κ : ℝ) (Ua Ub : Matrix σ σ ℂ) : Matrix (Fin 2 × σ) (Fin 2 × σ) ℂ :=
  Matrix.kroneckerMap (· * ·) (Vk κ)ᴴ (1 : Matrix σ σ ℂ) * ctrlPair Ua Ub *
    Matrix.kroneckerMap (· * ·) (Vk κ) (1 : Matrix σ σ ℂ)

/-- Put a new ancilla qubit in front of a register of `j` qubits:
`Fin 2 × ((Fin j → Fin 2) × σ) ≃ (Fin (j+1) → Fin 2) × σ`. -/
def ancEquiv (j : ℕ) (σ : Type*) : Fin 2 × ((Fin j → Fin 2) × σ) ≃ (Fin (j + 1) → Fin 2) × σ :=
  (Equiv.prodAssoc (Fin 2) (Fin j → Fin 2) σ).symm.trans
    (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (j + 1) => Fin 2)) (Equiv.refl σ))

/-- The addition tree for `j + 1` terms with weights `w` (p. 3): on `j` ancilla qubits it applies
`∑_q w_q U_q / ∑_q w_q` on outcome `0…0`. Step `j + 1` is the Lemma-2 circuit with
`κ = (w_0 + ⋯ + w_j)/w_{j+1}`, `Ua` = the tree of the first `j + 1` terms and `Ub = 1 ⊗ U_{j+1}`;
its ancilla becomes qubit `0` of the register. -/
noncomputable def addTree :
    (j : ℕ) → (Fin (j + 1) → ℝ) → (Fin (j + 1) → Matrix σ σ ℂ) →
      Matrix ((Fin j → Fin 2) × σ) ((Fin j → Fin 2) × σ) ℂ
  | 0, _, U => fun a b => U 0 a.2 b.2
  | j + 1, w, U =>
      Matrix.reindex (ancEquiv j σ) (ancEquiv j σ)
        (lemma2Circuit ((∑ q : Fin (j + 1), w q.castSucc) / w (Fin.last (j + 1)))
          (addTree j (fun q => w q.castSucc) (fun q => U q.castSucc))
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin j → Fin 2) (Fin j → Fin 2) ℂ)
            (U (Fin.last (j + 1)))))

/-- The addition tree for `p` terms on `p − 1` ancilla qubits (the zero matrix when `p = 0`). -/
noncomputable def addTreeN :
    (p : ℕ) → (Fin p → ℝ) → (Fin p → Matrix σ σ ℂ) →
      Matrix ((Fin (p - 1) → Fin 2) × σ) ((Fin (p - 1) → Fin 2) × σ) ℂ
  | 0, _, _ => 0
  | j + 1, w, U => addTree j w U

end circuits

section protocol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indices with `C_q > 0`. -/
noncomputable def posSet {k : ℕ} (C : Fin (k + 1) → ℝ) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun q => 0 < C q)

/-- The indices with `C_q < 0`. -/
noncomputable def negSet {k : ℕ} (C : Fin (k + 1) → ℝ) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun q => C q < 0)

/-- The positive indices in increasing order. -/
noncomputable def posIdx {k : ℕ} (C : Fin (k + 1) → ℝ) : Fin (posSet C).card → Fin (k + 1) :=
  fun i => (posSet C).orderEmbOfFin rfl i

/-- The negative indices in increasing order. -/
noncomputable def negIdx {k : ℕ} (C : Fin (k + 1) → ℝ) : Fin (negSet C).card → Fin (k + 1) :=
  fun i => (negSet C).orderEmbOfFin rfl i

/-- The ancilla register of Theorem 3's protocol: the subtraction qubit, the `p − 1` addition qubits
of the positive tree and the `n − 1` addition qubits of the negative tree. -/
abbrev LcuAnc {k : ℕ} (C : Fin (k + 1) → ℝ) : Type :=
  Fin 2 × ((Fin ((posSet C).card - 1) → Fin 2) × (Fin ((negSet C).card - 1) → Fin 2))

/-- Theorem 3's protocol for `V = ∑_q C_q U_q` (p. 3), as a matrix on `LcuAnc C × ι`. -/
noncomputable def lcuProtocol {k : ℕ} (C : Fin (k + 1) → ℝ) (U : Fin (k + 1) → Matrix ι ι ℂ) :
    Matrix (LcuAnc C × ι) (LcuAnc C × ι) ℂ :=
  let p := (posSet C).card
  let n := (negSet C).card
  let A := addTreeN p (fun i => C (posIdx C i)) (fun i => U (posIdx C i))
  let B := addTreeN n (fun i => |C (negIdx C i)|) (fun i => U (negIdx C i))
  -- `A` acts on its own ancillas and the system, the identity on `B`'s ancillas; likewise `B`.
  let liftA : Matrix (((Fin (p - 1) → Fin 2) × (Fin (n - 1) → Fin 2)) × ι)
      (((Fin (p - 1) → Fin 2) × (Fin (n - 1) → Fin 2)) × ι) ℂ :=
    fun x y => if x.1.2 = y.1.2 then A (x.1.1, x.2) (y.1.1, y.2) else 0
  let liftB : Matrix (((Fin (p - 1) → Fin 2) × (Fin (n - 1) → Fin 2)) × ι)
      (((Fin (p - 1) → Fin 2) × (Fin (n - 1) → Fin 2)) × ι) ℂ :=
    fun x y => if x.1.1 = y.1.1 then B (x.1.2, x.2) (y.1.2, y.2) else 0
  let W : Matrix (Fin 2 × (((Fin (p - 1) → Fin 2) × (Fin (n - 1) → Fin 2)) × ι))
      (Fin 2 × (((Fin (p - 1) → Fin 2) × (Fin (n - 1) → Fin 2)) × ι)) ℂ :=
    if 0 < p ∧ 0 < n then lemma2Circuit (kappa C) liftA (-liftB)
    else if 0 < p then Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) liftA
    else Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (-liftB)
  Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm W

/-- `P₊`: the probability that some addition qubit reads `1`, on input `|0⟩|ψ⟩`. -/
noncomputable def addFailProb {k : ℕ} {C : Fin (k + 1) → ℝ}
    (W : Matrix (LcuAnc C × ι) (LcuAnc C × ι) ℂ) (ψ : ι → ℂ) : ℝ :=
  ∑ o ∈ Finset.univ.filter (fun o : LcuAnc C => o.2 ≠ 0), vnorm (block W o 0 *ᵥ ψ) ^ 2

/-- `P₋`: the probability that every addition qubit reads `0` and the subtraction qubit reads `1`,
on input `|0⟩|ψ⟩`. -/
noncomputable def subFailProb {k : ℕ} {C : Fin (k + 1) → ℝ}
    (W : Matrix (LcuAnc C × ι) (LcuAnc C × ι) ℂ) (ψ : ι → ℂ) : ℝ :=
  vnorm (block W ((1 : Fin 2), (0 : (Fin ((posSet C).card - 1) → Fin 2) ×
    (Fin ((negSet C).card - 1) → Fin 2))) 0 *ᵥ ψ) ^ 2

/-- The select operation `∑_m |m⟩⟨m| ⊗ U_m` on an ancilla `ℂ^{k+1}` (Figure 3). -/
def selectU {k : ℕ} (U : Fin (k + 1) → Matrix ι ι ℂ) :
    Matrix (Fin (k + 1) × ι) (Fin (k + 1) × ι) ℂ :=
  fun x y => if x.1 = y.1 then U x.1 x.2 y.2 else 0

/-- A circuit of the form of Figure 3: prepare the ancilla with `A`, apply `selectU`, apply `B`
(Eq. (A2)). -/
def fig3Circuit {k : ℕ} (A B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (U : Fin (k + 1) → Matrix ι ι ℂ) : Matrix (Fin (k + 1) × ι) (Fin (k + 1) × ι) ℂ :=
  Matrix.kroneckerMap (· * ·) B (1 : Matrix ι ι ℂ) * selectU U *
    Matrix.kroneckerMap (· * ·) A (1 : Matrix ι ι ℂ)

/-- The success probability of a Figure-3 circuit on input `|0⟩|ψ⟩`: the probability of outcome
`0`. -/
noncomputable def fig3SuccessProb {k : ℕ} (A B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (U : Fin (k + 1) → Matrix ι ι ℂ) (ψ : ι → ℂ) : ℝ :=
  vnorm (block (fig3Circuit A B U) 0 0 *ᵥ ψ) ^ 2

end protocol

end HamSimLCU


