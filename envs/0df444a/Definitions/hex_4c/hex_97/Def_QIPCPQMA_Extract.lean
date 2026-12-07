-- Prove2me | Definitions.hex_4c.hex_97.Def_QIPCPQMA_Extract
-- name    : QIPCPQMA_Extract
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:22.44647+00:00
-- url     : https://prove2.me/theorems/4c970b9b-4ff6-5871-92a9-c7d9fc4f71cc
-- title:
--   Global measurement extraction: block registers, validity check, operators $Q_i$, round unitaries
-- statement:
--   The system is $\mathsf P\otimes\mathsf X\otimes\mathsf W$: the prover's private register $\mathsf P$ (any finite dimension), the reported register $\mathsf X=(\mathsf X_1,\dots,\mathsf X_r)$ and the witness register $\mathsf W=(\mathsf W_1,\dots,\mathsf W_r)$, each cut into $r=M/m$ blocks of $m$ qubits (Notation 3.3). States are written as $\sum_{p,x,w}\alpha_{p,x,w}|p\rangle_{\mathsf P}|x\rangle_{\mathsf X}(S_W|w\rangle_{\mathsf W})$.
--
--   1. For a block-aligned $I\subseteq[M]$ the **validity check** (Definition 8.6) reads the string $r$ with $r_i=w_i$ on blocks inside $I$ and $r_i=x_i$ on blocks outside $I$, and rejects iff the tester $L_W$ rejects $r$; its rejection probability on the state is $\sum_{p,x,w}|\alpha_{p,x,w}|^2\Pr[L_W\text{ rejects }r]$.
--   2. The **partial composite decoder** (Definition 2.20) decodes $(x_1,\dots,x_i,w_{i+1},\dots,w_r)$, and $Q_{i,W}$ (eq. (3)) acts on $|p\rangle|x\rangle S_W|w\rangle$, with $T$ in $|0\rangle$, as the phase $(-1)^{f(KE_WD_W(x_1,\dots,x_i,w_{i+1},\dots,w_r))}$.
--   3. A **round unitary** $U_i$ acts only on $\mathsf P$, $\mathsf X_i$ and $\mathsf W_i$: $U_i=V\otimes I$.
--   4. The state after rounds $1,\dots,k$ is $U_k\cdots U_1\varphi$, and the weight of the components with $\mathrm{dist}(r,C_W)\ge\eta_qd_{q,W}-m$ is recorded as a function of the state.
--
--   These are the objects of Lemmas 8.8-8.10 and 9.6.
--
--   **Formalization Note** Positions are $0,\dots,M-1$ and blocks $0,\dots,r-1$ (the paper's block $i$ is block $i-1$ here); a block-aligned $I$ is given by the set of blocks it contains. The condition $\mathrm{dist}(r,C_W)\ge\eta_qd_{q,W}-m$ is written $\neg(\mathrm{dist}(r,C_W)+m<\eta_qd_{q,W})$ in $[0,\infty]$.
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 19, PDF 22, Notation 3.3 and eq. (3); p. 15, PDF 18, Definition 2.20; pp. 33-34, PDF 36-37, Definitions 8.6-8.7

import Definitions.hex_f5.hex_77.Def_QIPCPQMA_Setup

/-!
# Global measurement extraction: block registers, validity check, the operators `Q_i`

Baocheng Sun, Thomas Vidick, *Probabilistically Checking Quantum Proofs, with Interaction*,
arXiv:2606.09588v1, Notation 3.3, eq. (3) of Notation 3.4 (p. 19, PDF 22), Definition 2.20
(p. 15, PDF 18), Definitions 8.6–8.7 (pp. 33–34, PDF 36–37).

The system is `P ⊗ X ⊗ W`: the prover's private register `P` (any finite dimension), the
reported register `X = (X_1, …, X_r)` and the witness register `W = (W_1, …, W_r)`, each made of
`r = M/m` blocks of `m` qubits. States are written in the basis `|p⟩_P |x⟩_X (S_W |w⟩_W)`, as in
Lemmas 8.8–8.10: a state is its amplitude function `α : P × 𝔽₂^M × 𝔽₂^M → ℂ`,
`α(p, x, w) = α_{p,x,w}`. Positions are `Fin M` (0-based); position `j` lies in block
`⌊j/m⌋` (0-based), i.e. in the paper's block `⌊j/m⌋ + 1`.
-/

namespace QIPCPQMA

open Matrix

/-- The string read by the validity check of Definition 8.6 for the block-aligned set `I`
encoded by `sel` (`sel b = true` iff the 0-based block `b` is contained in `I`): block `b`
is taken from the witness outcome `w` when `b ⊆ I` and from the reported string `x` otherwise
(the string `r` of Lemma 8.8). -/
def mixSel {M : ℕ} (m : ℕ) (sel : ℕ → Bool) (x w : F2Vec M) : F2Vec M :=
  fun j => if sel (j.val / m) then w j else x j

/-- Definition 2.20: the input `(x_1, …, x_i, w_{i+1}, …, w_{M/m})` of the partial composite
decoder `D_{p,W,i}(x, w) = D_W(x_1, …, x_i, w_{i+1}, …, w_{M/m})`, `i ∈ {0, …, M/m}`. -/
def partialMix {M : ℕ} (m i : ℕ) (x w : F2Vec M) : F2Vec M :=
  mixSel m (fun b => decide (i ≤ b)) x w

/-- Definition 8.6 (validity check) on the state `α` with tester `L_W` sampling `N` rows of
`H_W`: the verifier reads, for each query, the witness qubit in basis `W` (block in `I`) or the
reported bit (block outside `I`), and rejects iff `L_W` rejects. Measuring in the basis
`|p⟩|x⟩S_W|w⟩`, its rejection probability is
`∑_{p,x,w} |α_{p,x,w}|² · Pr[L_W rejects r(x, w)]`. -/
noncomputable def validityRej {P : Type*} [Fintype P] {c M : ℕ}
    (HW : Matrix (Fin c) (Fin M) (ZMod 2)) (N m : ℕ) (sel : ℕ → Bool)
    (α : P × F2Vec M × F2Vec M → ℂ) : ℝ :=
  ∑ pxw, ‖α pxw‖ ^ 2 * rowTesterRejProb HW N (mixSel m sel pxw.2.1 pxw.2.2)

/-- Eq. (3) with the register `T` in `|0⟩`:
`Q_{i,W} = S_W^† D^†_{p,W,i} (Z_{f̃})_T D_{p,W,i} S_W` acts on `|p⟩|x⟩S_W|w⟩` as the phase
`(-1)^{f(K E_W D_W(x_1,…,x_i,w_{i+1},…,w_r))}`. As a matrix in the basis `|p⟩|x⟩S_W|w⟩` it is
diagonal. -/
noncomputable def extractQ (C : CodeSetup) (W : PauliBasis) (P : Type*) [Fintype P]
    [DecidableEq P] (m i : ℕ) (f : F2Vec C.B → ZMod 2) :
    Matrix (P × F2Vec C.M × F2Vec C.M) (P × F2Vec C.M × F2Vec C.M) ℂ :=
  phaseOp fun pxw => f (C.K W *ᵥ (C.E W *ᵥ C.D W (partialMix m i pxw.2.1 pxw.2.2)))

/-- The positions of the paper's block `i` (`i ∈ [r]`, 1-based): `j` with `⌊j/m⌋ = i − 1`. -/
abbrev BlockPos (M m i : ℕ) := {j : Fin M // j.val / m = i - 1}

/-- The joint action `U_i` of verifier and prover during round `i` of the measurement extraction
(Lemma 8.9): a unitary on `P ⊗ X ⊗ W` that acts only on the prover register `P` and on the
round-`i` blocks `X_i`, `W_i`, i.e. `U_i = V ⊗ I` with `V` acting on `P ⊗ X_i ⊗ W_i`
(written in the basis `|p⟩|x⟩S_W|w⟩`; `S_W` is a product of single-qubit gates). -/
def IsRoundUnitary {P : Type*} [Fintype P] [DecidableEq P] {M : ℕ} (m i : ℕ)
    (U : Matrix (P × F2Vec M × F2Vec M) (P × F2Vec M × F2Vec M) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (P × F2Vec M × F2Vec M) ℂ ∧
  ∃ V : Matrix (P × (BlockPos M m i → ZMod 2) × (BlockPos M m i → ZMod 2))
      (P × (BlockPos M m i → ZMod 2) × (BlockPos M m i → ZMod 2)) ℂ,
    ∀ p' x' w' p x w,
      U (p', x', w') (p, x, w) =
        if ∀ j : Fin M, j.val / m ≠ i - 1 → x' j = x j ∧ w' j = w j then
          V (p', fun j => x' j.1, fun j => w' j.1) (p, fun j => x j.1, fun j => w j.1)
        else 0

/-- The state after rounds `1, …, k` of the extraction: `U_k ⋯ U_1 φ`. -/
noncomputable def applyRounds {ι : Type*} [Fintype ι] (U : ℕ → Matrix ι ι ℂ) (φ : ι → ℂ) :
    ℕ → ι → ℂ
  | 0 => φ
  | k + 1 => U (k + 1) *ᵥ applyRounds U φ k

/-- `∑_{dist(r, C_W) ≥ η_q d_{q,W} − m} |α_{p,x,w}|²` with `r = r(x, w)` given by `rOf`. The
condition `dist(r, C_W) ≥ η_q d_{q,W} − m` is written `¬ (dist + m < η_q d_{q,W})`, which for
`d_{q,W} = ∞` never holds. -/
noncomputable def farWeight (C : CodeSetup) (W : PauliBasis) {P : Type*} [Fintype P] (m : ℕ)
    (rOf : F2Vec C.M → F2Vec C.M → F2Vec C.M) (α : P × F2Vec C.M × F2Vec C.M → ℂ) : ℝ := by
  classical
  exact ∑ pxw, if BelowEtaD C.ηq (C.dW W) ((distCode (C.H W) (rOf pxw.2.1 pxw.2.2) : ℝ) + m)
    then 0 else ‖α pxw‖ ^ 2

end QIPCPQMA


