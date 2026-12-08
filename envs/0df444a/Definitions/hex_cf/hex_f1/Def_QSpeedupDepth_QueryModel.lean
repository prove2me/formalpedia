-- Prove2me | Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
-- name    : QSpeedupDepth_QueryModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:18.50964+00:00
-- url     : https://prove2.me/theorems/cff11e9a-da3c-52d1-9465-abc35dfbd2c4
-- title:
--   t-parallel d-round quantum query algorithms, acceptance probability, query weights, the distributions D_x^(r), η-regularity, Acc/Rej/δ
-- statement:
--   A **$t$-parallel $d$-round quantum query algorithm** on inputs $x\in\{0,1\}^N$ (Definition 5.3): one query register is $\mathbb C^{[N]}\otimes\mathbb C^2$ with the phase oracle $O_x|i\rangle|b\rangle=(-1)^{x_ib}|i\rangle|b\rangle$; the algorithm has unitaries $U_1,\dots,U_d$ on $(\mathbb C^{[N]}\otimes\mathbb C^2)^{\otimes t}\otimes\mathbb C^{a}$ (ancilla of dimension $a$), a starting unit vector $|0\rangle$ and a measurement operator $M_0$ (a contraction). Pre-query states $|\psi^{(r)}(x)\rangle=U_rO_x^{\otimes t}\cdots U_2O_x^{\otimes t}U_1|0\rangle$, final state $|\Psi(x)\rangle=O_x^{\otimes t}|\psi^{(d)}(x)\rangle$, acceptance probability $f(x)=\|M_0|\Psi(x)\rangle\|^2$. A $t$-query algorithm is the case of $1$ register and $t$ rounds.
--
--   **Query weights** (Definitions 5.4, 5.5): $w_i^{(r)}(x)=\langle\psi^{(r)}(x)|\Pi_i^{(t)}|\psi^{(r)}(x)\rangle$ with $\Pi_i^{(t)}$ the projector onto "some register holds index $i$", $W_i(x)=\sum_{r\in[d]}w_i^{(r)}(x)$; $w_S^{(r)}(x)=\langle\psi^{(r)}(x)|\Pi_S^{(t)}|\psi^{(r)}(x)\rangle$ with $\Pi_S^{(t)}$ the projector onto "the set of distinct queried indices is $S$", and $D_x^{(r)}$ the distribution $S\mapsto w_S^{(r)}(x)$. **$\eta$-regular** (Definition 4.1): $\mathbb E_x[W_i(x)]\le\eta$ for all $i$, $x$ uniform. $\mathrm{Acc}_f=\{f\ge2/3\}$, $\mathrm{Rej}_f=\{f\le1/3\}$, $\delta=\min\{\Pr[\mathrm{Acc}_f],\Pr[\mathrm{Rej}_f]\}$; $\Pr_x[|f-\mathbb Ef|\ge\varepsilon]$ and its strict version; $\Pi_{\cap B}=\sum_{S\cap B\ne\emptyset}\Pi_S$; $\Delta(x,y)$.
--
--   **Formalization Note** Indices are `Fin N`, rounds are 1-based ($\psi^{(r)}=0$ outside $[1,d]$). $|0\rangle$ is any unit vector (`init`): $U_1|0\rangle$ ranges over all unit vectors either way. Unitaries are linear isometry equivalences; $M_0$ is a linear map with $\|M_0v\|\le\|v\|$, i.e. $M_0^\dagger M_0\le1$, exactly the measurement operators of two-outcome measurements. Uniform probabilities and expectations over $\{0,1\}^N$ are finite averages.
-- source:
--   arXiv:2608.19158v1, Definitions 4.1, 5.3, 5.4, 5.5, pp. 6, 15-17; §5 p. 13

import Mathlib

set_option autoImplicit false

namespace QSpeedupDepth

/-! Blanc, Docter, Strassle, Tan, *Quantum Speedups Require Structure or Depth*, arXiv:2608.19158v1,
§5.1–5.2 (pp. 15–17), Definitions 4.1, 5.3, 5.4, 5.5, and the notation of §4.1 and §5 (pp. 7, 13).
Indices are `Fin N` (the paper's `[N] = {1, …, N}`), inputs are `x : Fin N → Bool`. -/

/-- An input `x ∈ {0,1}^N`. -/
abbrev Cube (N : ℕ) := Fin N → Bool

/-- Basis of one query register `ℂ^{[N]} ⊗ ℂ²`: an index `i` and a bit `b` (`|i⟩|b⟩`). -/
abbrev RegBasis (N : ℕ) := Fin N × Bool

/-- Basis of the whole space `(ℂ^{[N]} ⊗ ℂ²)^{⊗t} ⊗ ℂ^{anc}`: `t` query registers and an ancilla. -/
abbrev QBasis (N t anc : ℕ) := (Fin t → RegBasis N) × Fin anc

/-- State vectors on `(ℂ^{[N]} ⊗ ℂ²)^{⊗t} ⊗ ℂ^{anc}` (Euclidean norm). -/
abbrev QState (N t anc : ℕ) := EuclideanSpace ℂ (QBasis N t anc)

/-- The phase of `O_x^{⊗t} ⊗ 1` on a basis state: `∏_j (−1)^{x_{i_j} b_j}` (phase oracle
`O_x |i⟩|b⟩ = (−1)^{x_i b} |i⟩|b⟩`, §5.1, p. 15). -/
def phase {N t anc : ℕ} (x : Cube N) (b : QBasis N t anc) : ℂ :=
  ∏ j : Fin t, if (x (b.1 j).1 && (b.1 j).2) then -1 else 1

/-- The `t`-parallel phase oracle `O_x^{⊗t}` (acting as the identity on the ancilla). -/
noncomputable def oracle {N t anc : ℕ} (x : Cube N) (v : QState N t anc) : QState N t anc :=
  WithLp.toLp 2 (fun b => phase x b * v b)

/-- **`t`-parallel `d`-round quantum query algorithm** (Definition 5.3, p. 15; Figure 2). Unitaries
`U_1, …, U_d` (here `U 0, …, U (d-1)`) on `(ℂ^{[N]} ⊗ ℂ²)^{⊗t} ⊗ ℂ^{anc}`, the starting unit vector
`|0⟩` (`init`), and a measurement operator `M_0` (a contraction, `M_0^† M_0 ≤ 1`). -/
structure ParallelQueryAlg (N t d : ℕ) where
  /-- dimension of the ancilla register -/
  anc : ℕ
  /-- the starting vector `|0⟩` -/
  init : QState N t anc
  init_norm : ‖init‖ = 1
  /-- the unitaries `U_1, …, U_d` (0-based) -/
  U : Fin d → (QState N t anc ≃ₗᵢ[ℂ] QState N t anc)
  /-- the measurement operator `M_0` -/
  M0 : QState N t anc →ₗ[ℂ] QState N t anc
  M0_contr : ∀ v, ‖M0 v‖ ≤ ‖v‖

namespace ParallelQueryAlg

variable {N t d : ℕ}

/-- `preAux A x k = |ψ^{(k+1)}(x)⟩ = U_{k+1} O_x^{⊗t} ⋯ U_2 O_x^{⊗t} U_1 |0⟩`. -/
noncomputable def preAux (A : ParallelQueryAlg N t d) (x : Cube N) :
    (k : ℕ) → k < d → QState N t A.anc
  | 0, h => A.U ⟨0, h⟩ A.init
  | k + 1, h => A.U ⟨k + 1, h⟩ (oracle x (preAux A x k (Nat.lt_of_succ_lt h)))

/-- **Pre-query state** `|ψ^{(r)}(x)⟩` of round `r ∈ [d]` (1-based; `0` outside `[1, d]`):
`|ψ^{(r)}(x)⟩ = U_r O_x^{⊗t} ⋯ U_2 O_x^{⊗t} U_1 |0⟩` (Definition 5.3, p. 15). -/
noncomputable def psi (A : ParallelQueryAlg N t d) (r : ℕ) (x : Cube N) : QState N t A.anc :=
  if h : 1 ≤ r ∧ r ≤ d then preAux A x (r - 1) (by omega) else 0

/-- **Final state** `|Ψ(x)⟩ = O_x^{⊗t} |ψ^{(d)}(x)⟩` (Definition 5.3; `|0⟩` if `d = 0`). -/
noncomputable def finalState (A : ParallelQueryAlg N t d) (x : Cube N) : QState N t A.anc :=
  if 1 ≤ d then oracle x (A.psi d x) else A.init

/-- **Acceptance probability** `f(x) = ‖M_0 |Ψ(x)⟩‖²` (Definition 5.3). -/
noncomputable def acc (A : ParallelQueryAlg N t d) (x : Cube N) : ℝ :=
  ‖A.M0 (A.finalState x)‖ ^ 2

end ParallelQueryAlg

/-! ### Uniform probability over `{0,1}^N` -/

open Classical in
/-- `Pr_{x ∼ {0,1}^N}[P x]` for uniform `x` (§5, p. 13: all probabilities are over uniform `x`). -/
noncomputable def prX {N : ℕ} (P : Cube N → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / 2 ^ N

/-- `Pr[A] = Pr_x[x ∈ A]` for `A ⊆ {0,1}^N`. -/
noncomputable def prSet {N : ℕ} (A : Set (Cube N)) : ℝ := prX (fun x => x ∈ A)

/-- `E_{x ∼ {0,1}^N}[f(x)]` for uniform `x`. -/
noncomputable def EX {N : ℕ} (f : Cube N → ℝ) : ℝ := (∑ x, f x) / 2 ^ N

/-! ### Query weights (Definitions 5.4, 5.5) -/

/-- The set of distinct indices `{i_1, …, i_t}` held by the query registers of a basis state. -/
def qset {N t anc : ℕ} (b : QBasis N t anc) : Finset (Fin N) :=
  Finset.univ.image (fun j => (b.1 j).1)

namespace ParallelQueryAlg

variable {N t d : ℕ}

/-- **Index query weight** `w_i^{(r)}(x) = ⟨ψ^{(r)}(x)| Π_i^{(t)} |ψ^{(r)}(x)⟩` (Definition 5.4, p. 16),
`Π_i^{(t)} = 1 − ⊗_j (1 − E_i^{(j,t)})` the projector onto "some register holds index `i`". -/
noncomputable def w (A : ParallelQueryAlg N t d) (i : Fin N) (r : ℕ) (x : Cube N) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => i ∈ qset b), ‖(A.psi r x) b‖ ^ 2

/-- **Total query weight** `W_i(x) = Σ_{r ∈ [d]} w_i^{(r)}(x)` (Definition 5.4). -/
noncomputable def W (A : ParallelQueryAlg N t d) (i : Fin N) (x : Cube N) : ℝ :=
  ∑ r ∈ Finset.Icc 1 d, A.w i r x

/-- **Set query weight** `w_S^{(r)}(x) = ⟨ψ^{(r)}(x)| Π_S^{(t)} |ψ^{(r)}(x)⟩` (Definition 5.5, p. 16),
`Π_S^{(t)}` the projector onto "the set of distinct queried indices is exactly `S`". -/
noncomputable def wSet (A : ParallelQueryAlg N t d) (S : Finset (Fin N)) (r : ℕ) (x : Cube N) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => qset b = S), ‖(A.psi r x) b‖ ^ 2

/-- **The distribution `D_x^{(r)}`** over sets `S ⊆ [N]`: `Pr_{S ∼ D_x^{(r)}}[S = S] = w_S^{(r)}(x)`
(§5.2, p. 17), as a weight function on `Finset (Fin N)`. -/
noncomputable def Dx (A : ParallelQueryAlg N t d) (r : ℕ) (x : Cube N) : Finset (Fin N) → ℝ :=
  fun S => A.wSet S r x

/-- **Expected query weight** `E_x[W_i(x)]` for uniform `x`. -/
noncomputable def EW (A : ParallelQueryAlg N t d) (i : Fin N) : ℝ := EX (A.W i)

/-- **η-regularity** (Definition 4.1, p. 6): `E_x[W_i(x)] ≤ η` for every `i ∈ [N]`. -/
def IsRegular (A : ParallelQueryAlg N t d) (η : ℝ) : Prop := ∀ i, A.EW i ≤ η

/-- `Acc_f = {x : f(x) ≥ 2/3}` (§4.1, p. 7; §5, p. 13). -/
def AccSet (A : ParallelQueryAlg N t d) : Set (Cube N) := {x | (2 / 3 : ℝ) ≤ A.acc x}

/-- `Rej_f = {x : f(x) ≤ 1/3}`. -/
def RejSet (A : ParallelQueryAlg N t d) : Set (Cube N) := {x | A.acc x ≤ (1 / 3 : ℝ)}

/-- `δ := min{Pr[Acc_f], Pr[Rej_f]}` (Lemma 4.2, Lemma 4.3, Theorem 4, Conjectures 1, 2). -/
noncomputable def deltaAR (A : ParallelQueryAlg N t d) : ℝ := min (prSet A.AccSet) (prSet A.RejSet)

/-- `Pr_x[|f(x) − E[f]| ≥ ε]` (Theorem 9, Corollary 8.4, Claims 8.3, 8.5, Proposition 8.2). -/
noncomputable def devProb (A : ParallelQueryAlg N t d) (ε : ℝ) : ℝ :=
  prX (fun x => ε ≤ |A.acc x - EX A.acc|)

/-- `Pr_x[|f(x) − E[f]| > ε]` (the strict deviation of Claim 8.1, p. 31). -/
noncomputable def devProbGt (A : ParallelQueryAlg N t d) (ε : ℝ) : ℝ :=
  prX (fun x => ε < |A.acc x - EX A.acc|)

end ParallelQueryAlg

/-- The projector `Π_{∩B} = Σ_{S ∩ B ≠ ∅} Π_S^{(t)}` (Appendix B, p. 49) applied to a vector: keep the
coordinates whose set of queried indices meets `B`. -/
noncomputable def projHit {N t anc : ℕ} (B : Finset (Fin N)) (v : QState N t anc) : QState N t anc :=
  WithLp.toLp 2 (fun b => if (qset b ∩ B).Nonempty then v b else 0)

/-- `∆(x, y) = {i ∈ [N] : x_i ≠ y_i}` (§5, p. 13). -/
def delta {N : ℕ} (x y : Cube N) : Finset (Fin N) := Finset.univ.filter (fun i => x i ≠ y i)

end QSpeedupDepth


