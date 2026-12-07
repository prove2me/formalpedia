-- Prove2me | Definitions.hex_c2.hex_8e.Def_NeutronDiffQ_BlockEnc
-- name    : NeutronDiffQ_BlockEnc
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:10.2626+00:00
-- url     : https://prove2.me/theorems/c28ee8f6-1e1b-5c28-8e7a-2b4278db12fa
-- title:
--   Block encodings (Definition 1) and the register model of Lemma 11
-- statement:
--   **Block encoding** (Definition 1). An $(s+q)$-qubit unitary $U$ is an $(\alpha,q,\epsilon)$-block encoding of an $s$-qubit operator $A$ if
--   $$\big\|A-\alpha(\langle0|^{\otimes q}\otimes I)\,U\,(|0\rangle^{\otimes q}\otimes I)\big\|\le\epsilon .$$
--   Here the ancilla register and its zero state are given explicitly, and $\|\cdot\|$ is the spectral norm.
--
--   **Top-left embedding** (Definition 11 (1.)). For $A\in\mathbb C^{N_r\times N_c}$ and $m\ge\max(N_r,N_c)$, $A'=\begin{pmatrix}A&0\\0&0\end{pmatrix}\in\mathbb C^{m\times m}$.
--
--   **Registers of Lemma 11.** $r,c$ have $b$ qubits ($m=2^b$ basis states), $r_{\rm slack},c_{\rm slack}$ one qubit each, and $\mathrm{anc}$ has $q$ qubits. The column oracle $P$ acts on $(r,r_{\rm slack},c,\mathrm{anc})$, the row oracle $Q$ on $(c,c_{\rm slack},r,\mathrm{anc})$, each tensored with the identity on the remaining register; $\mathrm{swap}_{r,c}$ exchanges $r$ and $c$. Column and row sums are $c_k=\sum_j|A_{jk}|$, $r_j=\sum_k|A_{jk}|$, $c_{\max}=\max_kc_k$, $r_{\max}=\max_jr_j$.
--
--   **Formalization Note** The full space is ordered $(r,r_{\rm slack},c,c_{\rm slack},\mathrm{anc})$; for the block encoding it is regrouped as ancillas $(r,r_{\rm slack},c_{\rm slack},\mathrm{anc})$ (a $(b+2+q)$-qubit register) times the system register $c$. Indices are 0-based, as in Lemma 11.
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Definition 1, p. 7; Definition 11 (1.), p. 21; Lemma 11, p. 23

import Mathlib

open scoped Matrix

/-!
Block encodings (Definition 1, p. 7) and the register model of Lemma 11 (p. 23) of
arXiv:2604.05098v2: registers `r`, `c` (`b` qubits each), `rslack`, `cslack` (1 qubit each) and
`anc` (`q` qubits); the column oracle `P` acting on `(r, rslack, c, anc)`, the row oracle `Q`
acting on `(c, cslack, r, anc)`, and `swap_{r,c}`.
-/

namespace NeutronDiffQ

/-- The spectral (`ℓ²` operator) norm of a complex matrix. -/
noncomputable def specNormC {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖

/-- **Definition 1** (p. 7), on an ancilla register `Anc` and a system register `Sys`:
the unitary `U` is an `(α, ·, ε)`-block encoding of `A` if
`‖A − α (⟨a₀| ⊗ I) U (|a₀⟩ ⊗ I)‖ ≤ ε`, where `a₀` is the all-zero ancilla state.
(With `Anc = Fin (2^q)` and `Sys = Fin (2^s)` this is the paper's `(α, q, ε)`-block encoding of
an `s`-qubit operator by an `(s + q)`-qubit unitary.) -/
def IsBlockEncoding {Anc Sys : Type*} [Fintype Anc] [DecidableEq Anc] [Fintype Sys]
    [DecidableEq Sys] (U : Matrix (Anc × Sys) (Anc × Sys) ℂ) (a₀ : Anc) (α ε : ℝ)
    (A : Matrix Sys Sys ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Anc × Sys) ℂ ∧
    specNormC (A - (α : ℂ) • Matrix.of fun j k => U (a₀, j) (a₀, k)) ≤ ε

/-- **Definition 11** (1.), (86): the `m × m` top-left zero embedding `A' = [[A, 0], [0, 0]]` of
`A ∈ ℂ^{N_r × N_c}` (0-indexed). -/
def embedTL {Nr Nc : ℕ} (m : ℕ) (A : Matrix (Fin Nr) (Fin Nc) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun j k => if h : (j : ℕ) < Nr ∧ (k : ℕ) < Nc then A ⟨j, h.1⟩ ⟨k, h.2⟩ else 0

/-- The five registers of Lemma 11 in the order `(r, rslack, c, cslack, anc)`. -/
abbrev Reg (b q : ℕ) := Fin (2 ^ b) × Fin 2 × Fin (2 ^ b) × Fin 2 × Fin (2 ^ q)

/-- The four registers `P` acts on, in the order `(r, rslack, c, anc)`. -/
abbrev RegP (b q : ℕ) := Fin (2 ^ b) × Fin 2 × Fin (2 ^ b) × Fin (2 ^ q)

/-- The four registers `Q` acts on, in the order `(c, cslack, r, anc)`. -/
abbrev RegQ (b q : ℕ) := Fin (2 ^ b) × Fin 2 × Fin (2 ^ b) × Fin (2 ^ q)

/-- `P ⊗ I_cslack` on the five registers. -/
def liftP {b q : ℕ} (P : Matrix (RegP b q) (RegP b q) ℂ) : Matrix (Reg b q) (Reg b q) ℂ :=
  fun x y => if x.2.2.2.1 = y.2.2.2.1 then
    P (x.1, x.2.1, x.2.2.1, x.2.2.2.2) (y.1, y.2.1, y.2.2.1, y.2.2.2.2) else 0

/-- `Q ⊗ I_rslack` on the five registers (`Q` reads `(c, cslack, r, anc)`). -/
def liftQ {b q : ℕ} (Q : Matrix (RegQ b q) (RegQ b q) ℂ) : Matrix (Reg b q) (Reg b q) ℂ :=
  fun x y => if x.2.1 = y.2.1 then
    Q (x.2.2.1, x.2.2.2.1, x.1, x.2.2.2.2) (y.2.2.1, y.2.2.2.1, y.1, y.2.2.2.2) else 0

/-- `swap_{r,c}`, the permutation exchanging the contents of the registers `r` and `c`. -/
def swapRC (b q : ℕ) : Matrix (Reg b q) (Reg b q) ℂ :=
  fun x y => if x = (y.2.2.1, y.2.1, y.1, y.2.2.2.1, y.2.2.2.2) then 1 else 0

/-- Regroup an operator on `(r, rslack, c, cslack, anc)` as an operator on
`(ancillas) × (system)` with ancillas `(r, rslack, cslack, anc)` (a `(b + 2 + q)`-qubit register)
and system register `c`. -/
def toAncSys {b q : ℕ} (U : Matrix (Reg b q) (Reg b q) ℂ) :
    Matrix ((Fin (2 ^ b) × Fin 2 × Fin 2 × Fin (2 ^ q)) × Fin (2 ^ b))
      ((Fin (2 ^ b) × Fin 2 × Fin 2 × Fin (2 ^ q)) × Fin (2 ^ b)) ℂ :=
  fun x y => U (x.1.1, x.1.2.1, x.2, x.1.2.2.1, x.1.2.2.2)
    (y.1.1, y.1.2.1, y.2, y.1.2.2.1, y.1.2.2.2)

/-- `c_k = Σ_j |A_jk|`. -/
noncomputable def colSum {Nr Nc : ℕ} (A : Matrix (Fin Nr) (Fin Nc) ℂ) (k : Fin Nc) : ℝ :=
  ∑ j, ‖A j k‖

/-- `r_j = Σ_k |A_jk|`. -/
noncomputable def rowSum {Nr Nc : ℕ} (A : Matrix (Fin Nr) (Fin Nc) ℂ) (j : Fin Nr) : ℝ :=
  ∑ k, ‖A j k‖

/-- `c_max = max_k c_k`. -/
noncomputable def cmax {Nr Nc : ℕ} (A : Matrix (Fin Nr) (Fin Nc) ℂ) : ℝ := ⨆ k, colSum A k

/-- `r_max = max_j r_j`. -/
noncomputable def rmax {Nr Nc : ℕ} (A : Matrix (Fin Nr) (Fin Nc) ℂ) : ℝ := ⨆ j, rowSum A j

end NeutronDiffQ


