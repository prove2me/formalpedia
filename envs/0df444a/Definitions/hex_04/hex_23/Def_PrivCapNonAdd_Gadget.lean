-- Prove2me | Definitions.hex_04.hex_23.Def_PrivCapNonAdd_Gadget
-- name    : PrivCapNonAdd_Gadget
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:31.736343+00:00
-- url     : https://prove2.me/theorems/04231b3c-9470-591a-94e4-40ff55f105e4
-- title:
--   Weyl operators, the channel $\mathcal T^k_{\mathcal N}$ (Eq. (12)), the 50% erasure channel, the measured registers $J_1,\dots,J_k$
-- statement:
--   * **Weyl operators** (p. 2): identify $E$ with $\mathbb Z_{|E|}$. For $j=(p,q)\in E\times E$ let $W_j=X^pZ^q$, where $X|x\rangle=|x+1\rangle$ and $Z|x\rangle=e^{2\pi ix/|E|}|x\rangle$. These are $|E|^2$ unitaries.
--   * **The channel $\mathcal T^k_{\mathcal N}$** (Eq. (12), Fig. 1) for $\mathcal N=\operatorname{Tr}_EV(\cdot)V^\dagger$ and $k\ge1$. The control input is $A_1=A_{11}\otimes\dots\otimes A_{1k}$, each $A_{1\ell}$ of dimension $|E|^2$ with computational basis $\{|j\rangle\}_{j\in E\times E}$, so $c=|E|^{2k}$. The data input is $A_2$. The label is $U\in U(A_1)$, Haar distributed and output classically as $B_0$. For fixed $U$ the channel applies $U$ to $A_1$, measures $A_{11}$ (outcome $j$), discards $A_{12},\dots,A_{1k}$, applies $V:A_2\to B_2\otimes E$, and then applies $W_j$ to $E$, which is output as $B_1$:
--   $$\mathcal T^k_{\mathcal N}(\rho)=\int dU\,[U]^{B_0}\otimes\sum_jW_jV\big(\operatorname{Tr}_{A_1}[U\rho U^\dagger|j\rangle\langle j|^{A_{11}}]\big)V^\dagger W_j^\dagger.$$
--   Its Stinespring isometry at $U$ is $|x_1\rangle|x_2\rangle\mapsto\sum_j(W_jV|x_2\rangle)^{B_1B_2}\otimes\big((|j\rangle\langle j|^{A_{11}}\otimes\mathbb 1)U|x_1\rangle\big)^{A_1}$. The environment, $A_1$, holds the discarded registers and a copy of $j$.
--   * **50% erasure channel** $\mathcal A$ of input dimension $c$ (p. 3), with quantum output $C$ and flag $D=\mathbb C^2$: $\mathcal A(\rho)=\tfrac12\rho\otimes|0\rangle\langle0|_D+\tfrac12|c_0\rangle\langle c_0|_C\otimes|1\rangle\langle1|_D$, for a fixed erased state $c_0$. The isometry is $|x\rangle\mapsto(|x\rangle|0\rangle|0,c_0\rangle+|c_0\rangle|1\rangle|1,x\rangle)/\sqrt2$, so the environment holds a copy of the flag.
--   * The input $\sigma^{A_1A_2C}=\Phi^{A_1C}\otimes\rho^{A_2}$ of p. 3, where $\Phi$ is maximally entangled of dimension $c\times c$ and $C\cong A_1$. The erasure-flag blocks of the output and of the environment give the coherent information of $\mathcal T^k_{\mathcal N}\otimes\mathcal A$ in the branch with flag $f$ (each flag value has probability $\tfrac12$): $I_c^{(f)}=\int[H(2\cdot\text{output block }f)-H(2\cdot\text{environment block }f)]\,dU$.
--   * **Measured registers** (pp. 6–7). For a state $\sigma$ on $A_1\otimes M$ and a unitary $U$, the post-measurement blocks are $\langle\vec j|U\sigma U^\dagger|\vec j\rangle$. They form the cq state $\sum_{\vec j}[\vec j]\otimes\langle\vec j|U\sigma U^\dagger|\vec j\rangle$ with classical registers $J_1,\dots,J_k$. For sets $S,T$ of registers we use its entropies $H(J_SM)$, $H(J_S)$ and $H(M)$, and the mutual informations $I(J_S;M)=H(J_S)+H(M)-H(J_SM)$ and $I(J_S;J_T)=H(J_S)+H(J_T)-H(J_SJ_T)$.
--   * For $\mathcal T^k_{\mathcal N}\otimes\mathcal E$ with input $\phi^{A_1A_2A_3}$: $\sigma^{A_1A_2B_3}=(\mathrm{id}_{A_1A_2}\otimes\mathcal E)\phi$, and $I(J_S;A_2B_3\mid B_0)$ is the average of $I(J_S;A_2B_3)$ over the Haar unitary $U$ and the label of $\mathcal E$. The outcome $\vec j$ has probability $p_{\vec j}(U)=\operatorname{Tr}\langle\vec j|U\phi U^\dagger|\vec j\rangle$, and the collapsed state is $\phi_{\vec j}(U)=\langle\vec j|U\phi U^\dagger|\vec j\rangle/p_{\vec j}(U)$. Finally, $\delta(k)=(5+4\log_2|E|)/k$.
--
--   **Formalization Note** The registers are indexed $0,\dots,k-1$, and the computational basis of $A_{1\ell}$ is indexed by $E\times E$. Weyl operators use the bijection `Fintype.equivFin` between $E$ and $\mathbb Z_{|E|}$. Any choice gives a unitary error basis with the twirling property $\frac1{|E|^2}\sum_jW_jXW_j^\dagger=\operatorname{Tr}(X)\mathbb 1/|E|$, which is the only property the paper uses. $k$ is a positive natural number.
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, p. 2 (Weyl operators, Fig. 1), p. 3 (erasure channel, input $\Phi\otimes\rho$), p. 5 (Eq. (12)), pp. 6–7 (Lemma 4, Propositions 5–6, $p_{j}(U)$, $\phi_{j}(U)$), p. 3 (Theorem 1, $\delta(k)$)

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel

/-!
# The channel `𝒯^k_𝒩`, the 50% erasure channel, and the classical registers `J₁ … J_k`

Li, Winter, Zou, Guo, *The private capacity of quantum channels is not additive*,
arXiv:0903.4308v2, p. 2 (Weyl operators, Fig. 1), p. 3 (50% erasure channel, the input
`Φ^{A1C} ⊗ ρ^{A2}`), p. 5 (Eq. (12), Lemma 2), p. 6 (Lemma 4, mutual information, conditioning on
`B0`, the post-measurement ensemble `p_{j}(U)`, `φ_{j}(U)`).

* **Weyl operators** on `E` (p. 2): with `E ≅ ℤ_{|E|}` (via `Fintype.equivFin`), `W_{(p,q)} = X^p Z^q`,
  `X|x⟩ = |x + 1⟩`, `Z|x⟩ = e^{2πi x/|E|}|x⟩`, indexed by `j = (p, q) ∈ E × E` (`|E|²` operators).
* **`𝒯^k_𝒩`** (Eq. (12), Fig. 1), for an isometry `V : A2 → B2 ⊗ E` and `k ≥ 1`: the control input
  `A1 = A11 ⊗ … ⊗ A1k`, each `A1ℓ ≅ ℂ^{E × E}` with its computational basis, so `c = |E|^{2k}`; the
  label is `U ∈ U(A1)`, Haar distributed, output classically in `B0`; for fixed `U` the channel
  applies `U`, measures `A11` (outcome `j`), discards `A12 … A1k`, applies `V`, then `W_j` on `E`,
  which is output as `B1`:
  `𝒯^k_𝒩(ρ) = ∫ dU [U]^{B0} ⊗ Σ_j W_j V (Tr_{A1}[U ρ U† |j⟩⟨j|^{A11}]) V† W_j†`.
  Its Stinespring isometry for fixed `U` sends `|x₁⟩|x₂⟩` to
  `Σ_j (W_j V|x₂⟩)^{B2 B1} ⊗ ((|j⟩⟨j|^{A11} ⊗ 1) U|x₁⟩)^{A1}`; the environment `A1` holds the
  discarded registers and (in its first slot) a copy of the outcome `j`.
  Output order: `B1 × B2` (here `e × b`).
* **50% erasure channel** `𝒜` of input dimension `c` (p. 3): input `C`, outputs `C` and a flag
  `D ≅ ℂ²`, `𝒜(ρ) = ½ ρ ⊗ |0⟩⟨0|_D + ½ |c₀⟩⟨c₀|_C ⊗ |1⟩⟨1|_D` (flag `0`: not erased, `1`: erased;
  `c₀` a fixed erased state). Stinespring isometry
  `|x⟩ ↦ (|x⟩_C|0⟩_D|0, c₀⟩_F + |c₀⟩_C|1⟩_D|1, x⟩_F)/√2`; the environment `F = ℂ² ⊗ C` holds a copy
  of the flag, so the complement is `½ |0,c₀⟩⟨0,c₀| + ½ |1⟩⟨1| ⊗ ρ`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace PrivCapNonAdd

variable {a2 b e a3 b3 m c : Type} [Fintype a2] [DecidableEq a2] [Fintype b] [DecidableEq b]
  [Fintype e] [DecidableEq e] [Fintype a3] [DecidableEq a3] [Fintype b3] [DecidableEq b3]
  [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]

/-- The discrete Weyl operator `W_{(p,q)} = X^p Z^q` on `ℂ^E` (p. 2), `E ≅ ℤ_{|E|}` via
`Fintype.equivFin`: `(W_{(p,q)})_{i,j} = [i = j + p] · e^{2πi q j/|E|}`. -/
def weyl (e : Type) [Fintype e] [DecidableEq e] (pq : e × e) : Matrix e e ℂ :=
  fun i j =>
    if (Fintype.equivFin e i) = (Fintype.equivFin e j) + (Fintype.equivFin e pq.1) then
      Complex.exp (2 * Real.pi * Complex.I *
        (((Fintype.equivFin e pq.2 : ℕ) * (Fintype.equivFin e j : ℕ) : ℕ) : ℂ) /
          (Fintype.card e : ℂ))
    else 0

/-- The control register `A1 = A11 ⊗ … ⊗ A1k` of `𝒯^k_𝒩`, each `A1ℓ ≅ ℂ^{E × E}` (Fig. 1);
its dimension is `c = |E|^{2k}`. -/
abbrev CtrlReg (k : ℕ) (e : Type) := Fin k → e × e

/-- The Stinespring isometry of `𝒯^k_𝒩` at the label value `U` (Eq. (12)):
input `A1 ⊗ A2`, output `B1 ⊗ B2 = ℂ^E ⊗ ℂ^B`, environment `A1`,
`|x₁⟩|x₂⟩ ↦ Σ_j (W_j V|x₂⟩) ⊗ (|j⟩⟨j|^{A11} ⊗ 1) U|x₁⟩`. -/
def gadgetIso (V : Matrix (b × e) a2 ℂ) (k : ℕ+) (U : Ud (CtrlReg k e)) :
    Matrix ((e × b) × CtrlReg k e) (CtrlReg k e × a2) ℂ :=
  fun p q => (U : Matrix (CtrlReg k e) (CtrlReg k e) ℂ) p.2 q.1 *
    ∑ ε : e, weyl e (p.2 ⟨0, k.pos⟩) p.1.1 ε * V (p.1.2, ε) q.2

/-- **The channel `𝒯^k_𝒩`** (Eq. (12), Fig. 1) of the channel `𝒩 = Tr_E V(·)V†`, for `k ≥ 1`:
label `U` Haar distributed on `U(A1)`, Stinespring isometry `gadgetIso V k U`. -/
def gadget (V : Matrix (b × e) a2 ℂ) (k : ℕ+) : LChannel (CtrlReg k e × a2) (e × b) where
  Ω := Ud (CtrlReg k e)
  μ := haarU (CtrlReg k e)
  E := CtrlReg k e
  iso := gadgetIso V k

/-- The Stinespring isometry of the 50% erasure channel with input `C = ℂ^c` and erased state
`c₀` (p. 3): `|x⟩ ↦ (|x⟩_C|0⟩_D|0, c₀⟩_F + |c₀⟩_C|1⟩_D|1, x⟩_F)/√2`. -/
def erasureIso (c : Type) [Fintype c] [DecidableEq c] (c₀ : c) :
    Matrix ((c × Fin 2) × (Fin 2 × c)) c ℂ :=
  fun p x => ((Real.sqrt 2)⁻¹ : ℂ) *
    ((if p.1.1 = x ∧ p.1.2 = 0 ∧ p.2.1 = 0 ∧ p.2.2 = c₀ then 1 else 0) +
     (if p.1.1 = c₀ ∧ p.1.2 = 1 ∧ p.2.1 = 1 ∧ p.2.2 = x then 1 else 0))

/-- **The 50% erasure channel** `𝒜` of input dimension `|c|` (p. 3), as an ordinary channel:
`𝒜(ρ) = ½ ρ ⊗ |0⟩⟨0|_D + ½ |c₀⟩⟨c₀|_C ⊗ |1⟩⟨1|_D`. -/
def erasure (c : Type) [Fintype c] [DecidableEq c] (c₀ : c) : LChannel c (c × Fin 2) :=
  LChannel.ofIso (erasureIso c c₀)

/-- The input `σ^{A1A2C} = Φ^{A1C} ⊗ ρ^{A2}` of p. 3, with `Φ` the maximally entangled state of
`A1 ⊗ C`, `C ≅ A1` (dimension `c × c`), on `(A1 ⊗ A2) ⊗ C`. -/
def maxEntInput {a1 : Type} [Fintype a1] [DecidableEq a1] (ρ : Matrix a2 a2 ℂ) :
    Matrix ((a1 × a2) × a1) ((a1 × a2) × a1) ℂ :=
  fun i j => (if i.1.1 = i.2 ∧ j.1.1 = j.2 then ((Fintype.card a1 : ℂ))⁻¹ else 0) * ρ i.1.2 j.1.2

/-- The block of an output on `X ⊗ (C ⊗ D)` with erasure flag `D = f`. -/
def flagBlockOut {y a1 : Type} (X : Matrix (y × (a1 × Fin 2)) (y × (a1 × Fin 2)) ℂ) (f : Fin 2) :
    Matrix (y × a1) (y × a1) ℂ :=
  fun i j => X (i.1, (i.2, f)) (j.1, (j.2, f))

/-- The block of an environment state on `Y ⊗ (F_D ⊗ F_C)` with (copied) erasure flag `f`. -/
def flagBlockEnv {y a1 : Type} (X : Matrix (y × (Fin 2 × a1)) (y × (Fin 2 × a1)) ℂ) (f : Fin 2) :
    Matrix (y × a1) (y × a1) ℂ :=
  fun i j => X (i.1, (f, i.2)) (j.1, (f, j.2))

/-- The coherent information of `𝒯^k_𝒩 ⊗ 𝒜` in the branch where the erasure flag is `f`
(`f = 0`: not erased, `f = 1`: erased), conditional on `B0`: both flag values have probability `½`,
and `I_c^{f} = ∫ [H(2·(output block f)) − H(2·(environment block f))] dU`. -/
def branchCohInfo (V : Matrix (b × e) a2 ℂ) (k : ℕ+) (c₀ : CtrlReg k e)
    (σ : Matrix ((CtrlReg k e × a2) × CtrlReg k e) ((CtrlReg k e × a2) × CtrlReg k e) ℂ)
    (f : Fin 2) : ℝ :=
  ∫ ω, (entropy ((2 : ℂ) • flagBlockOut (((gadget V k).tensor (erasure _ c₀)).out ω σ) f) -
        entropy ((2 : ℂ) • flagBlockEnv (((gadget V k).tensor (erasure _ c₀)).comp ω σ) f))
    ∂((gadget V k).tensor (erasure _ c₀)).μ

/-! ## The measured registers `J₁, …, J_k` (pp. 6–7) -/

/-- The unnormalized post-measurement block `⟨j|U σ U†|j⟩` on `M` for a state `σ` on `A1 ⊗ M`
and outcome `j` of the computational-basis measurement of `A1` after `U` (Lemma 4;
`p_j(U) φ_j(U) = ⟨j|U φ U†|j⟩`, p. 6). -/
def measBlock {a1 : Type} [Fintype a1] [DecidableEq a1] (U : Ud a1)
    (σ : Matrix (a1 × m) (a1 × m) ℂ) (j : a1) : Matrix m m ℂ :=
  fun y y' => ∑ x, ∑ x', (U : Matrix a1 a1 ℂ) j x * σ (x, y) (x', y') *
    star ((U : Matrix a1 a1 ℂ) j x')

/-- For a classical-quantum state `Σ_{j⃗} [j⃗] ⊗ q(j⃗)` with classical registers `J_1 … J_k`
(values in `J`) and quantum system `M`: `H(J_S M)` for a set `S` of registers. -/
def cqEntJQ {k : ℕ} {J : Type} [Fintype J] [DecidableEq J] (S : Finset (Fin k))
    (q : (Fin k → J) → Matrix m m ℂ) : ℝ :=
  ∑ s : (S → J), entropy (∑ j ∈ Finset.univ.filter (fun j : Fin k → J => ∀ i : S, j i = s i), q j)

/-- `H(J_S)` (Shannon entropy in bits of the marginal of `J_S`) of the cq state `q`. -/
def cqEntJ {k : ℕ} {J : Type} [Fintype J] [DecidableEq J] (S : Finset (Fin k))
    (q : (Fin k → J) → Matrix m m ℂ) : ℝ :=
  (∑ s : (S → J), Real.negMulLog
    (∑ j ∈ Finset.univ.filter (fun j : Fin k → J => ∀ i : S, j i = s i), (Matrix.trace (q j)).re))
    / Real.log 2

/-- `H(M)` of the cq state `q`. -/
def cqEntQ {k : ℕ} {J : Type} [Fintype J] [DecidableEq J] (q : (Fin k → J) → Matrix m m ℂ) : ℝ :=
  entropy (∑ j, q j)

/-- Mutual information `I(J_S ; M) = H(J_S) + H(M) − H(J_S M)` (p. 6). -/
def cqMutJQ {k : ℕ} {J : Type} [Fintype J] [DecidableEq J] (S : Finset (Fin k))
    (q : (Fin k → J) → Matrix m m ℂ) : ℝ :=
  cqEntJ S q + cqEntQ q - cqEntJQ S q

/-- Mutual information `I(J_S ; J_T) = H(J_S) + H(J_T) − H(J_S J_T)` between disjoint sets of
classical registers (p. 6). -/
def cqMutJJ {k : ℕ} {J : Type} [Fintype J] [DecidableEq J] (S T : Finset (Fin k))
    (q : (Fin k → J) → Matrix m m ℂ) : ℝ :=
  cqEntJ S q + cqEntJ T q - cqEntJ (S ∪ T) q

/-- Reassociation `(A1 ⊗ A2) ⊗ X → A1 ⊗ (A2 ⊗ X)` of an operator. -/
def reassoc {a1 x : Type} (X : Matrix ((a1 × a2) × x) ((a1 × a2) × x) ℂ) :
    Matrix (a1 × (a2 × x)) (a1 × (a2 × x)) ℂ :=
  fun i j => X ((i.1, i.2.1), i.2.2) ((j.1, j.2.1), j.2.2)

/-- `Tr_{A1}` of an operator on `(A1 ⊗ A2) ⊗ A3`. -/
def traceA1 {a1 : Type} [Fintype a1] (X : Matrix ((a1 × a2) × a3) ((a1 × a2) × a3) ℂ) :
    Matrix (a2 × a3) (a2 × a3) ℂ :=
  fun i j => ∑ x, X ((x, i.1), i.2) ((x, j.1), j.2)

/-- For `𝒯^k_𝒩 ⊗ 𝓔` with input `φ^{A1A2A3}`: the state `σ^{A1A2B3} = (id_{A1A2} ⊗ 𝓔_ω) φ` at the
label value `ω` of `𝓔`, on `A1 ⊗ (A2 ⊗ B3)` (Propositions 5, 6). -/
def sigmaOut {k : ℕ+} (𝓔 : LChannel a3 b3) (ω : 𝓔.Ω)
    (φ : Matrix ((CtrlReg k e × a2) × a3) ((CtrlReg k e × a2) × a3) ℂ) :
    Matrix (CtrlReg k e × (a2 × b3)) (CtrlReg k e × (a2 × b3)) ℂ :=
  reassoc (idTensor (CtrlReg k e × a2) (𝓔.out ω) φ)

/-- `I(J_S ; A2B3 | B0)` for `𝒯^k_𝒩 ⊗ 𝓔` with input `φ`: the average over the Haar unitary `U`
(and over the label of `𝓔`) of the mutual information between the measured registers `J_S` and
`A2B3` of the post-measurement state `Σ_{j⃗} [j⃗] ⊗ ⟨j⃗|U σ U†|j⃗⟩` (Propositions 5, 6). -/
def gadgetMutJQ {k : ℕ+} (𝓔 : LChannel a3 b3) (S : Finset (Fin k))
    (φ : Matrix ((CtrlReg k e × a2) × a3) ((CtrlReg k e × a2) × a3) ℂ) : ℝ :=
  ∫ p, cqMutJQ S (measBlock p.1 (sigmaOut 𝓔 p.2 φ)) ∂((haarU (CtrlReg k e)).prod 𝓔.μ)

/-- The probability `p_{j⃗}(U) = Tr ⟨j⃗|U φ U†|j⃗⟩` of outcome `j⃗` for input `φ^{A1A2A3}` (p. 6). -/
def collapseProb {k : ℕ+} (U : Ud (CtrlReg k e))
    (φ : Matrix ((CtrlReg k e × a2) × a3) ((CtrlReg k e × a2) × a3) ℂ) (j : CtrlReg k e) : ℝ :=
  (Matrix.trace (measBlock U (reassoc φ) j)).re

/-- The collapsed state `φ_{j⃗}(U)^{A2A3} = ⟨j⃗|U φ U†|j⃗⟩ / p_{j⃗}(U)` (p. 6). -/
def collapseState {k : ℕ+} (U : Ud (CtrlReg k e))
    (φ : Matrix ((CtrlReg k e × a2) × a3) ((CtrlReg k e × a2) × a3) ℂ) (j : CtrlReg k e) :
    Matrix (a2 × a3) (a2 × a3) ℂ :=
  normalize (measBlock U (reassoc φ) j)

/-- `δ(k) = (5 + 4 log₂ |E|)/k` (Theorem 1). -/
def deltaK (e : Type) [Fintype e] (k : ℕ+) : ℝ :=
  (5 + 4 * Real.logb 2 (Fintype.card e)) / (k : ℝ)

end PrivCapNonAdd


