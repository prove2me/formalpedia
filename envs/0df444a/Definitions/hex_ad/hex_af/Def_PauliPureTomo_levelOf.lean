-- Prove2me | Definitions.hex_ad.hex_af.Def_PauliPureTomo_levelOf
-- name    : PauliPureTomo_levelOf
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:18.792479+00:00
-- url     : https://prove2.me/theorems/adaf491d-c6bd-5644-8f8d-d51e15c99d68
-- title:
--   Algorithms 3–4 (Choose-Indices, Build-Estimator), $L(x)$, $z_{j,t}$ and $r_j$
-- statement:
--   Section 5.2 (pp. 18–21). Fix $\alpha\in(0,1)$ and the constant $K$ of the algorithm, and set
--   $$n_0=K\lceil\log(1/\alpha)\rceil,\quad m_0=4n_0,\quad J=\lceil\log_2(1/\alpha)\rceil,\quad m_j=4^jm_0,\quad T_j=\lceil\alpha^{-2}/4^j\rceil .$$
--   **Algorithm 3**: for $j=0,\dots,J$ and $t=1,\dots,T_j$ draw $k_{j,t}$ uniformly from $[N]$ and query it $m_j$ times, receiving i.i.d. Rademacher samples $X_{j,t,1},\dots,X_{j,t,m_j}$ of mean $v_{k_{j,t}}$; all draws are independent.
--
--   **Algorithm 4**: $\mu^{(1)}$ is the mean of $X_{j,t,a}$ over $a\in(0,m_j/4]$ and $\mu^{(2)}$ over $a\in(m_j/4,m_j/2]$; $U_{j,t}=\mu^{(1)}\mu^{(2)}$, $\tilde U_{j,t}=\min(U_{j,t},16\cdot4^{-j})$; **Level-Check** $Z_{j,t}$: for $b=0,\dots,j$ let $\bar X_b$ be the mean of the $4^bn_0$ samples after position $m_j/2$; at the first $b$ with $|\bar X_b|>2^{-b}$ return $\mathbf 1[b=j]$, and return $0$ if there is none; $\hat r_{j,t}=\tilde U_{j,t}Z_{j,t}$ and $\hat r_j=T_j^{-1}\sum_t\hat r_{j,t}$.
--
--   **$L(x)$** for $x\in[-1,1]$: on one i.i.d. stream of Rademacher variables of mean $x$, let $\bar Y_b$ be the mean of its first $4^bn_0$ entries; $L(x)$ is the least $b\le J$ with $|\bar Y_b|>2^{-b}$, or $J+1$ if none. Then $z_{j,t}=\Pr[L(v_{k_{j,t}})=j\mid k_{j,t}]$ and
--   $$r_j=\mathbb E_{k\sim[N]}\big[v_k^2\,\mathbf 1[L(v_k)=j]\big]=\frac1N\sum_kv_k^2\Pr[L(v_k)=j].$$
--
--   **Formalization Note** Two declared repairs of the printed text. (1) *Constants*: the paper prints $m_0=2000\log(1/\alpha)$ (Algorithm 3), $m_0=1000\log(1/\alpha)$, $n_0=m_0/4$ (Algorithm 4) and $n_0=1000\log(1/\alpha^2)$ (proof of Lemma 19), and says "for small enough absolute constants in the algorithm" (p. 23); one parameter $K$ replaces them and the lemmas hold for all $K\ge K_0$. (2) *$L$*: the paper draws $n_b=4^Jn_0$ fresh samples per level, while Level-Check uses nested prefixes of one stream; with the printed $L$, $Z_{j,t}$ would not have the law of $\mathbf 1[L(v_{k_{j,t}})=j]$ (p. 20), so $L$ is the "infinite version of Level-Check" on one stream (p. 19). Samples are bits with sign $\mathrm{sgn}(b)$ and $\Pr[b]=\tfrac12(1+\mathrm{sgn}(b)x)$; probabilities and expectations are exact finite sums over the samples read.
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Algorithms 3–4, pp. 18–19; definition of L(x), p. 19; z_{j,t}, p. 20; r_j, p. 21

import Mathlib
import Definitions.hex_2b.hex_48.Def_PauliPureTomo_basisWeight

/-!
# Algorithms 3 and 4 (Choose-Indices, Build-Estimator) and the level function `L`

Grewal, Gupta, He, Sen, Singhal, arXiv:2601.04444v2, Section 5.2, Algorithms 3–4
(pp. 18–19), the definition of `L(x)` (p. 19), `z_{j,t}` (p. 20) and `r_j` (p. 21).

Parameters: accuracy `α ∈ (0,1)` and the constant `K` of the algorithm (declared repair of the
printed constants): `n₀ = K⌈log(1/α)⌉`, `m₀ = 4n₀`, `J = ⌈log₂(1/α)⌉`, `m_j = 4^j m₀`,
`T_j = ⌈α^{-2}/4^j⌉`.

Rademacher samples are bits `b` with value `sgn b ∈ {±1}` (`false ↦ +1`); a sample of mean `x`
has `Pr[b] = (1 + sgn b · x)/2`. A *stream* is `y : ℕ → Bool`; `radProb x m E` and
`radExp x m f` are the probability and expectation over the first `m` entries of an i.i.d.
stream of mean `x` (the remaining entries are set to `false` and never read by the events used).

For one pair `(j, t)`, conditioned on `k_{j,t}` (so `x = v_{k_{j,t}}`), the samples
`X_{j,t,1}, …, X_{j,t,m_j}` are the stream entries `0, …, m_j − 1`; then
* `mu1 = µ(1)` is the mean of entries `[0, m_j/4)`, `mu2 = µ(2)` of `[m_j/4, m_j/2)`;
* `levelCheck = Z_{j,t}`: for `b = 0, …, j`, the mean of the `4^b n₀` entries starting at
  `m_j/2`; at the first `b` where its absolute value exceeds `2^{−b}` return `1[b = j]`;
  otherwise `0`;
* `rhatJT = r̂_{j,t} = min(µ(1)µ(2), 16·4^{−j}) · Z_{j,t}`.

`levelOf` is `L` (declared repair): the first `b ≤ J` at which the mean of the first `4^b n₀`
entries of ONE stream exceeds `2^{−b}` in absolute value, else `J + 1`. With this definition
`Z_{j,t}` has the law of `1[L(v_{k_{j,t}}) = j]` given `k_{j,t}` (p. 20).

For a level `j`, a sample of Algorithm 3 is `s : Fin T_j → Fin N × (Fin m_j → Bool)` (the index
`k_{j,t}` and its `m_j` answers); `levelWeight` is its probability (`k_{j,t}` uniform on `[N]`,
answers i.i.d. of mean `v_{k_{j,t}}`, all independent), `rhatLevel = r̂_j = T_j^{-1} Σ_t r̂_{j,t}`.
`rTrue = r_j = E_{k∼[N]}[v_k² 1[L(v_k) = j]]`, the expectation also over the randomness of `L`.
-/

set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace PauliPureTomo

/-- `J = ⌈log₂(1/α)⌉`. -/
def levelsJ (α : ℝ) : ℕ := ⌈Real.logb 2 (1 / α)⌉₊

/-- `n₀ = K⌈log(1/α)⌉`. -/
def baseN0 (K : ℕ) (α : ℝ) : ℕ := K * ⌈Real.log (1 / α)⌉₊

/-- `m_j = 4^j m₀` with `m₀ = 4 n₀`. -/
def mLevel (K : ℕ) (α : ℝ) (j : ℕ) : ℕ := 4 ^ j * (4 * baseN0 K α)

/-- `T_j = ⌈α^{-2}/4^j⌉`. -/
def tLevel (α : ℝ) (j : ℕ) : ℕ := ⌈(α ^ 2)⁻¹ / 4 ^ j⌉₊

/-- The probability of the Rademacher bit `b` when the mean is `x`. -/
def radWeight (x : ℝ) (b : Bool) : ℝ := (1 + sgn b * x) / 2

/-- A finite sample as a stream (entries beyond `m` are `false`). -/
def extendStream {m : ℕ} (y : Fin m → Bool) : ℕ → Bool :=
  fun a => if h : a < m then y ⟨a, h⟩ else false

/-- Probability of `E` over the first `m` entries of an i.i.d. stream of mean `x`. -/
def radProb (x : ℝ) (m : ℕ) (E : (ℕ → Bool) → Prop) : ℝ := by
  classical
  exact ∑ y : Fin m → Bool, (∏ a, radWeight x (y a)) * if E (extendStream y) then 1 else 0

/-- Expectation of `f` over the first `m` entries of an i.i.d. stream of mean `x`. -/
def radExp (x : ℝ) (m : ℕ) (f : (ℕ → Bool) → ℝ) : ℝ :=
  ∑ y : Fin m → Bool, (∏ a, radWeight x (y a)) * f (extendStream y)

/-- Mean of the `len` entries of the stream starting at `start`. -/
def blockMean (y : ℕ → Bool) (start len : ℕ) : ℝ :=
  (∑ a ∈ Finset.range len, sgn (y (start + a))) / len

/-- `µ(1)` of Est-v-Squared. -/
def mu1 (K : ℕ) (α : ℝ) (j : ℕ) (y : ℕ → Bool) : ℝ := blockMean y 0 (mLevel K α j / 4)

/-- `µ(2)` of Est-v-Squared. -/
def mu2 (K : ℕ) (α : ℝ) (j : ℕ) (y : ℕ → Bool) : ℝ :=
  blockMean y (mLevel K α j / 4) (mLevel K α j / 4)

/-- `U_{j,t} = µ(1)µ(2)`. -/
def uStat (K : ℕ) (α : ℝ) (j : ℕ) (y : ℕ → Bool) : ℝ := mu1 K α j y * mu2 K α j y

/-- `Ũ_{j,t} = min(U_{j,t}, 16·4^{−j})`. -/
def uTilde (K : ℕ) (α : ℝ) (j : ℕ) (y : ℕ → Bool) : ℝ := min (uStat K α j y) (16 / 4 ^ j)

/-- `Z_{j,t} = ` Level-Check`(j, t)`. -/
def levelCheck (K : ℕ) (α : ℝ) (j : ℕ) (y : ℕ → Bool) : ℝ :=
  match (List.range (j + 1)).find? (fun b =>
      decide (((1 : ℝ) / 2) ^ b < |blockMean y (mLevel K α j / 2) (4 ^ b * baseN0 K α)|)) with
  | some b => if b = j then 1 else 0
  | none => 0

/-- `r̂_{j,t} = Ũ_{j,t} Z_{j,t}`. -/
def rhatJT (K : ℕ) (α : ℝ) (j : ℕ) (y : ℕ → Bool) : ℝ := uTilde K α j y * levelCheck K α j y

/-- `L(x)` evaluated on the stream `y`: the first `b ≤ J` with `|Ȳ_b| > 2^{−b}`, where `Ȳ_b` is
the mean of the first `4^b n₀` entries; `J + 1` if there is none. -/
def levelOf (K : ℕ) (α : ℝ) (y : ℕ → Bool) : ℕ :=
  match (List.range (levelsJ α + 1)).find? (fun b =>
      decide (((1 : ℝ) / 2) ^ b < |blockMean y 0 (4 ^ b * baseN0 K α)|)) with
  | some b => b
  | none => levelsJ α + 1

/-- The number of stream entries `L` reads: `4^J n₀`. -/
def levelLen (K : ℕ) (α : ℝ) : ℕ := 4 ^ levelsJ α * baseN0 K α

/-- `Pr[L(x) = j]` (so `z_{j,t} = levelProbAt K α (v k_{j,t}) j`). -/
def levelProbAt (K : ℕ) (α x : ℝ) (j : ℕ) : ℝ :=
  radProb x (levelLen K α) (fun y => levelOf K α y = j)

/-- Probability of a sample of level `j` of Algorithm 3. -/
def levelWeight {N T m : ℕ} (v : Fin N → ℝ) (s : Fin T → Fin N × (Fin m → Bool)) : ℝ :=
  ∏ t, ((1 : ℝ) / N * ∏ a, radWeight (v (s t).1) ((s t).2 a))

/-- `r̂_j = T_j^{-1} Σ_t r̂_{j,t}`. -/
def rhatLevel {N : ℕ} (K : ℕ) (α : ℝ) (j : ℕ)
    (s : Fin (tLevel α j) → Fin N × (Fin (mLevel K α j) → Bool)) : ℝ :=
  (∑ t, rhatJT K α j (extendStream (s t).2)) / tLevel α j

/-- `E[r̂_j]`. -/
def rhatLevelExp {N : ℕ} (K : ℕ) (α : ℝ) (v : Fin N → ℝ) (j : ℕ) : ℝ :=
  ∑ s : Fin (tLevel α j) → Fin N × (Fin (mLevel K α j) → Bool),
    levelWeight v s * rhatLevel K α j s

/-- `Pr[E(r̂_j)]`. -/
def rhatLevelProb {N : ℕ} (K : ℕ) (α : ℝ) (v : Fin N → ℝ) (j : ℕ) (E : ℝ → Prop) : ℝ := by
  classical
  exact ∑ s : Fin (tLevel α j) → Fin N × (Fin (mLevel K α j) → Bool),
    levelWeight v s * if E (rhatLevel K α j s) then 1 else 0

/-- `r_j = E_{k∼[N]}[v_k² 1[L(v_k) = j]]`. -/
def rTrue {N : ℕ} (K : ℕ) (α : ℝ) (v : Fin N → ℝ) (j : ℕ) : ℝ :=
  (∑ k, (v k) ^ 2 * levelProbAt K α (v k) j) / N

end PauliPureTomo


