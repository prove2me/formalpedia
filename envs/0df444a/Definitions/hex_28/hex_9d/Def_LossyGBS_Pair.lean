-- Prove2me | Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
-- name    : LossyGBS_Pair
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:44.48673+00:00
-- url     : https://prove2.me/theorems/289dd1e8-26f9-5749-bc96-2b5f27647976
-- title:
--   The pair construction $Q_{\rm pair}$, the hafnian sectors and $Q^{(j_*)}$
-- statement:
--   **Setting.** $M=N$, and the isometry is a unitary $U\in\mathbb C^{N\times N}$; every input has squeezing $r$ and survival $\eta$. Put
--   $$W=UU^T,\quad \alpha=\frac N2,\quad \tau=\frac{\eta m_0}{1+\eta n_0},\quad q=\tau^2,\quad g=\frac{\eta n_0(1-\eta)}{1+\eta n_0},\quad G=1+g .$$
--
--   1. **Core pair number.** $J\sim\mathrm{NB}(\alpha,1-q)$ with $p_j=\Pr(J=j)=(1-q)^\alpha(\alpha)_jq^j/j!$, where $(\alpha)_j$ is the rising factorial.
--   2. **Independent pairs.** Given $J=j$, draw $j$ ordered pairs $(i,k)$ independently with probability $|W_{ik}|^2/N$. Their endpoint counts form $b\in\mathbb N^N$, with law $q_j(b)$.
--   3. **Amplifier kernel.** $T_b(m)=\prod_i\mathbf 1_{m_i\ge b_i}\binom{m_i}{b_i}g^{m_i-b_i}/G^{m_i+1}$. The law $Q_{\rm pair}(m)=\sum_jp_j\sum_bq_j(b)T_b(m)$ samples $m$ from $T_b$.
--   4. **Hafnian sectors.** $\operatorname{haf}$ is the sum over perfect matchings of the product of matched entries. $W_b$ repeats row and column $i$ of $W$ exactly $b_i$ times. The exact sector law is $p_j(b)=\frac{j!}{(\alpha)_j}\frac{|\operatorname{haf}W_b|^2}{b!}$, and $M_j=(2j-1)!!$.
--   5. **Rejection step.** $a_j(b)=|\operatorname{haf}W_b|^2/(M_j\operatorname{haf}(|W_b|^{\circ2}))$ is the acceptance probability. A sector needs $(\mathbb E_{q_j}a_j)^{-1}$ proposals on average.
--   6. **$Q^{(j_*)}$.** It uses $p_J$ for the endpoints when $J\le j_*$ and $q_J$ otherwise, then $T_b$. The expected number of endpoint proposals is $\sum_{j\le j_*}p_j(\mathbb E_{q_j}a_j)^{-1}+\sum_{j>j_*}p_j$.
--
--   These are the samplers of the pair construction, which reaches the $N^{3/4}$ scale when all inputs are equally squeezed.
--
--   **Formalization Note** The hafnian runs over fixed-point-free involutions of a finite index type, with each edge counted once through a fixed enumeration. $W_b$ is indexed by $\Sigma_i\,\mathrm{Fin}(b_i)$. Sums over $b$ range over the finite set $\{b:|b|=2j\}$.
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, p. 5 (Eqs. (18)–(19)); SM p. 7 (PDF 13: Eqs. (S38)–(S41)), p. 9 (PDF 15: Eqs. (S58)–(S59), Sec. SIV E)

import Mathlib
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup

/-!
# The pair construction for equally squeezed inputs (`M = N`)

Lim, arXiv:2610.06526v1, p. 5 (Eqs. (18)–(20)); SM Sec. SIV (pp. 7–9, PDF 13–15),
Eqs. (S38)–(S43), (S58)–(S61).

Here `M = N`, the isometry is a unitary `U ∈ ℂ^{N×N}`, every input has squeezing `r` and survival
probability `η`.

* `W = U Uᵀ`, `α = N/2`, `τ = ηm₀/(1 + ηn₀)`, `q = τ²`, `g = ηn₀(1 − η)/(1 + ηn₀)`, `G = 1 + g`
  (Eq. (18), (S38)).
* `nbProb α q j = (1 − q)^α (α)_j q^j / j!`, the law of the core pair number `J ∼ NB(α, 1 − q)`
  with real shape `α` (Eq. (S41)); `(α)_j` is the rising factorial.
* `J` ordered pairs `(i, k)` are drawn independently with probability `|W_ik|²/N` (Eq. (19)); their
  endpoint counts `b ∈ ℕ^N` are amplified by the kernel
  `T_b(m) = ∏ᵢ 1_{mᵢ ≥ bᵢ} C(mᵢ, bᵢ) g^{mᵢ − bᵢ} / G^{mᵢ + 1}` (Eq. (S40)).  `pairLaw = Q_pair`.
* `haf` is the hafnian (sum over perfect matchings); `repMat W b = W_b` repeats row and column `i`
  of `W` exactly `bᵢ` times; `exactSector`, `indepSector` are `p_j(b)`, `q_j(b)` of Eq. (S58);
  `pairExactLaw j* = Q^{(j*)}` samples the endpoints exactly when `J ≤ j*` (Eqs. (S58)–(S60)).
-/

noncomputable section

open scoped ENNReal Matrix BigOperators

namespace LossyGBS

attribute [local instance] Classical.propDecidable

variable {N : ℕ}

/-- `W = U Uᵀ` (Eq. (18), (S38)). -/
def pairW (U : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := U * Uᵀ

/-- `τ = ηm₀/(1 + ηn₀)` (Eq. (18), (S38)). -/
def pairTau (r η : ℝ) : ℝ := η * m0 r / (1 + η * n0 r)

/-- `q = τ²` (Eq. (S38)). -/
def pairQ (r η : ℝ) : ℝ := pairTau r η ^ 2

/-- `g = ηn₀(1 − η)/(1 + ηn₀)` (Eq. (18), (S38)). -/
def pairG (r η : ℝ) : ℝ := η * n0 r * (1 - η) / (1 + η * n0 r)

/-- `G = 1 + g` (Eq. (18), (S38)). -/
def pairBigG (r η : ℝ) : ℝ := 1 + pairG r η

/-- The rising factorial `(α)_j = α(α + 1)⋯(α + j − 1)`. -/
def rising (α : ℝ) (j : ℕ) : ℝ := (ascPochhammer ℝ j).eval α

/-- `p_j = Pr(J = j) = (1 − q)^α (α)_j q^j / j!`, the negative binomial law `NB(α, 1 − q)` with
real shape `α` (Eq. (S41); the convention `Pr(j) = (s)_j p^s (1 − p)^j / j!`, SM p. 7). -/
def nbProb (α q : ℝ) (j : ℕ) : ℝ :=
  (1 - q) ^ α * rising α j * q ^ j / (j.factorial : ℝ)

/-- The core pair number law of Sec. SIV: `NB(N/2, 1 − q)`. -/
def pairNB (N : ℕ) (r η : ℝ) (j : ℕ) : ℝ := nbProb ((N : ℝ) / 2) (pairQ r η) j

/-- Endpoint counts `bᵢ = #{l : (f l).1 = i} + #{l : (f l).2 = i}` of `j` ordered pairs `f`. -/
def endpoints {j : ℕ} (f : Fin j → Fin N × Fin N) : Fin N → ℕ :=
  fun i => (Finset.univ.filter fun l => (f l).1 = i).card +
    (Finset.univ.filter fun l => (f l).2 = i).card

/-- Probability `∏_l |W_{(f l).1, (f l).2}|² / N` of drawing the ordered pairs `f` independently
with `Pr(i, k | one pair) = |W_ik|²/N` (Eq. (19)). -/
def pairWeight (U : Matrix (Fin N) (Fin N) ℂ) {j : ℕ} (f : Fin j → Fin N × Fin N) : ℝ :=
  ∏ l, ‖pairW U (f l).1 (f l).2‖ ^ 2 / (N : ℝ)

/-- The amplifier count kernel `T_b(m) = ∏ᵢ 1_{mᵢ ≥ bᵢ} C(mᵢ, bᵢ) g^{mᵢ − bᵢ} / G^{mᵢ + 1}`
(Eq. (S40)). -/
def ampKernel (g G : ℝ) (b m : Fin N → ℕ) : ℝ :=
  ∏ i, if b i ≤ m i then ((m i).choose (b i) : ℝ) * g ^ (m i - b i) / G ^ (m i + 1) else 0

/-- `Q_pair` (Eq. (19), Sec. SIV B): draw `J ∼ NB(N/2, 1 − q)`, `J` independent ordered pairs with
probability `|W_ik|²/N`, accumulate their endpoints in `b`, and sample `m` from `T_b`. -/
def pairLaw (U : Matrix (Fin N) (Fin N) ℂ) (r η : ℝ) (m : Fin N → ℕ) : ℝ :=
  ∑' j : ℕ, pairNB N r η j *
    ∑ f : Fin j → Fin N × Fin N, pairWeight U f *
      ampKernel (pairG r η) (pairBigG r η) (endpoints f) m

/-- The hafnian of a square matrix over a finite index type: the sum over perfect matchings `σ`
(fixed-point-free involutions) of the product of `A_{i σ(i)}` over the edges `{i, σ(i)}` (each
edge counted once, via a fixed enumeration of the index type).  `haf` of the empty matrix is `1`;
an odd size gives `0`. -/
def haf {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) : R :=
  ∑ σ ∈ (Finset.univ.filter fun σ : Equiv.Perm ι => (∀ i, σ i ≠ i) ∧ σ * σ = 1),
    ∏ i ∈ (Finset.univ.filter fun i => Fintype.equivFin ι i < Fintype.equivFin ι (σ i)),
      A i (σ i)

/-- `W_b`: row and column `i` of `A` repeated exactly `bᵢ` times (Sec. SIV E, SM p. 9, PDF 15),
indexed by `Σ i, Fin (bᵢ)`. -/
def repMat {R : Type*} (A : Matrix (Fin N) (Fin N) R) (b : Fin N → ℕ) :
    Matrix (Σ i, Fin (b i)) (Σ i, Fin (b i)) R :=
  fun x y => A x.1 y.1

/-- `b! = ∏ᵢ bᵢ!`. -/
def multiFact (b : Fin N → ℕ) : ℝ := ∏ i, ((b i).factorial : ℝ)

/-- `|W|^{∘2}`, the entrywise squared modulus. -/
def absSq (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℝ :=
  A.map fun w => ‖w‖ ^ 2

/-- The exact conditional sector law `p_j(b) = j!/(α)_j · |haf W_b|²/b!` of the endpoints given
`J = j` (Eq. (S58)). -/
def exactSector (U : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) (b : Fin N → ℕ) : ℝ :=
  (j.factorial : ℝ) / rising ((N : ℝ) / 2) j * ‖haf (repMat (pairW U) b)‖ ^ 2 / multiFact b

/-- The independent-pair conditional law `q_j(b)` of the endpoints given `J = j`: the probability
that `j` independent ordered pairs (Eq. (19)) have endpoint counts `b`. -/
def indepSector (U : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) (b : Fin N → ℕ) : ℝ :=
  ∑ f : Fin j → Fin N × Fin N, if endpoints f = b then pairWeight U f else 0

/-- The endpoint vectors with `|b| = 2j`. -/
def sectorSupport (N j : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N => Finset.range (2 * j + 1)).filter fun b => ∑ i, b i = 2 * j

/-- `M_j = (2j − 1)!!`, the number of perfect matchings of `2j` points (Eq. (S59)). -/
def numMatchings (j : ℕ) : ℝ := ((2 * j - 1).doubleFactorial : ℝ)

/-- The acceptance probability `a_j(b) = |haf W_b|² / (M_j haf(|W_b|^{∘2}))` (Eq. (S59)). -/
def acceptProb (U : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) (b : Fin N → ℕ) : ℝ :=
  ‖haf (repMat (pairW U) b)‖ ^ 2 / (numMatchings j * haf (repMat (absSq (pairW U)) b))

/-- `(E_{q_j} a_j)⁻¹`, the expected number of endpoint proposals of the rejection sampler in sector
`j` (Eq. (S59)). -/
def proposalMean (U : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) : ℝ :=
  (∑ b ∈ sectorSupport N j, indepSector U j b * acceptProb U j b)⁻¹

/-- `Q^{(j*)}` (Sec. SIV E): `J ∼ NB(N/2, 1 − q)`; if `J ≤ j*` the endpoints are drawn from the
exact sector law `p_J` (rejection sampling), otherwise from the independent-pair law `q_J`; then
`m` is drawn from `T_b` (Eq. (S40)). -/
def pairExactLaw (jstar : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) (r η : ℝ) (m : Fin N → ℕ) : ℝ :=
  ∑' j : ℕ, pairNB N r η j *
    ∑ b ∈ sectorSupport N j,
      (if j ≤ jstar then exactSector U j b else indepSector U j b) *
        ampKernel (pairG r η) (pairBigG r η) b m

/-- `E[endpoint proposals]` of `Q^{(j*)}`: `(E_{q_J} a_J)⁻¹` proposals (geometric number of trials)
when `J ≤ j*`, one proposal otherwise (Eq. (S61)). -/
def expectedProposals (jstar : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) (r η : ℝ) : ℝ :=
  ∑' j : ℕ, pairNB N r η j * (if j ≤ jstar then proposalMean U j else 1)

/-- The total-count law `k ↦ ∑_{|m| = k} Q(m)` of a law on `ℕ^N`. -/
def totalCountLaw (Q : (Fin N → ℕ) → ℝ) (k : ℕ) : ℝ :=
  ∑' m : Fin N → ℕ, if ∑ i, m i = k then Q m else 0

end LossyGBS


