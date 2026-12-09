-- Prove2me | Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
-- name    : HolmesPeres2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:31:45.81412+00:00
-- url     : https://prove2.me/theorems/796cfcc9-1535-5bd6-941b-3387cb338fee
-- title:
--   Lazy chains, visit counts, cover tails $P_x(\tau_L>t)$, $E_x[\tau_L]$, binomial and Poisson weights, $\Delta_v f$
-- statement:
--   IsStochastic $P$: $P(x,y)\ge0$ and rows sum to $1$. IsIrreducible $P$: for all $x,y$ some power has $P^n(x,y)>0$. lazy $P\,q=(1-q)I+qP$. visits $\omega\,v=\#\{0\le s\le t:\omega_s=v\}$ for a path $\omega_0,\dots,\omega_t$ (time $0$ and every hold count). Covered $L\,\omega$: visits $\ge L_v$ for every $v$. pathWeight $=\prod_{i<t}P(\omega_i,\omega_{i+1})$. coverTail $P\,x\,L\,t=P_x(\tau_L>t)$, the weight of the uncovered paths from $x$ of length $t$. expCover $P\,x\,L=\sum_{t\ge0}P_x(\tau_L>t)=E_x[\tau_L]$; with lazy $P\,q$ it is $E_x[\tau_L(q)]$, and with $P$ and requirement $k$ it is $f_x(k)$. binomP $m\,j\,s=\binom mj s^j(1-s)^{m-j}$, poissonP $\mu\,j=e^{-\mu}\mu^j/j!$. deltaV $f\,k\,v=f(k)-f(k-e_v)$ if $k_v\ge2$, else $0$. binomMix $f\,m\,s=E[f(K)]$ with independent $K_v-1\sim\mathrm{Bin}(m_v,s)$. alt: the chain on $\{A,B\}=\{0,1\}$ that alternates; twoState $\alpha\,\beta$: $A\to B$ w.p. $\alpha$, $B\to A$ w.p. $\beta$, else hold.
-- source:
--   M. Holmes, Y. Peres, Monotonicity of multiple-cover times under uniform speed-up, arXiv:2612.04666v1 (2026), Section 1 (lazy chain, $\ell_t$, $\tau_L$), Section 2 ($\sigma(k)$, $f_x$), Section 3 ($\Delta_v$), Section 4 (Lemma 4.1 setting), Section 5.1 and 5.2 (example chains)

import Mathlib

/-!
# Definitions for Holmes and Peres (2026), monotonicity of multiple-cover times

Source: Mark Holmes, Yuval Peres, *Monotonicity of multiple-cover times under uniform speed-up*,
arXiv:2612.04666v1 (2026), Sections 1 to 4.

Discrete-time Markov chains on a finite set `V` are handled through path sums. For a transition
matrix `P`, the probability that the chain started at `x` follows the path
`ω 0 = x, ω 1, …, ω t` is `∏_{i < t} P (ω i) (ω (i+1))`. The number of visits to `v` by time `t`
counts every time `0 ≤ s ≤ t` with `ω s = v` (time `0` and every hold count). The tail
`P_x(τ_L > t)` is the total weight of the paths of length `t` that have not yet made `L v` visits
to every `v`, and `E_x[τ_L] = ∑_{t ≥ 0} P_x(τ_L > t)` (tail-sum formula; a real `tsum`, which Lean
sets to `0` if the series diverges).
-/

namespace HolmesPeres2026

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `P` is a transition (stochastic) matrix. -/
def IsStochastic (P : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1

/-- `P` is irreducible: every state reaches every state with positive probability. -/
def IsIrreducible (P : V → V → ℝ) : Prop :=
  ∀ x y, ∃ n : ℕ, 0 < (Matrix.of P ^ n) x y

/-- The lazy chain `P_q = (1 - q) I + q P`. -/
def lazy (P : V → V → ℝ) (q : ℝ) : V → V → ℝ :=
  fun x y => (1 - q) * (if x = y then 1 else 0) + q * P x y

/-- `ℓ_t(v)`: the number of times `0 ≤ s ≤ t` with `ω s = v`. -/
def visits {t : ℕ} (ω : Fin (t + 1) → V) (v : V) : ℕ :=
  (Finset.univ.filter fun s => ω s = v).card

/-- The path `ω` has visited every `v` at least `L v` times. -/
def Covered (L : V → ℕ) {t : ℕ} (ω : Fin (t + 1) → V) : Prop :=
  ∀ v, L v ≤ visits ω v

instance (L : V → ℕ) {t : ℕ} (ω : Fin (t + 1) → V) : Decidable (Covered L ω) := by
  unfold Covered; infer_instance

/-- The probability weight `∏_{i < t} P(ω_i, ω_{i+1})` of a path. -/
def pathWeight (P : V → V → ℝ) {t : ℕ} (ω : Fin (t + 1) → V) : ℝ :=
  ∏ i : Fin t, P (ω i.castSucc) (ω i.succ)

/-- `P_x(τ_L > t)`: the weight of the paths from `x` of length `t` that are not yet covered. -/
def coverTail (P : V → V → ℝ) (x : V) (L : V → ℕ) (t : ℕ) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω : Fin (t + 1) → V => ω 0 = x ∧ ¬ Covered L ω), pathWeight P ω

/-- `E_x[τ_L] = ∑_{t ≥ 0} P_x(τ_L > t)`, the expected multiple-cover time. With `P` replaced by
`lazy P q` it is `E_x[τ_L(q)]`, and with requirement `k` and `P` itself it is `f_x(k)`. -/
noncomputable def expCover (P : V → V → ℝ) (x : V) (L : V → ℕ) : ℝ :=
  ∑' t, coverTail P x L t

/-- The binomial weight `C(m, j) s^j (1 - s)^(m - j)`, i.e. `P(K_v - 1 = j)` for
`K_v - 1 ∼ Bin(m, s)` (`0` for `j > m`). -/
def binomP (m j : ℕ) (s : ℝ) : ℝ := (m.choose j : ℝ) * s ^ j * (1 - s) ^ (m - j)

/-- The Poisson weight `e^{-μ} μ^j / j!`, i.e. `P(K_v - 1 = j)` for `K_v - 1 ∼ Poisson(μ)`. -/
noncomputable def poissonP (μ : ℝ) (j : ℕ) : ℝ := Real.exp (-μ) * μ ^ j / (j.factorial : ℝ)

/-- `Δ_v f(k) = f(k) - f(k - e_v)` if `k_v ≥ 2`, and `0` if `k_v ≤ 1`. -/
def deltaV (f : (V → ℕ) → ℝ) (k : V → ℕ) (v : V) : ℝ :=
  if 2 ≤ k v then f k - f (Function.update k v (k v - 1)) else 0

/-- `F(s) = E[f(K(s))]` where the `K_v(s) - 1 ∼ Bin(m_v, s)` are independent:
`∑_j f(j + 1) ∏_v C(m_v, j_v) s^{j_v} (1 - s)^{m_v - j_v}` over `0 ≤ j_v ≤ m_v`. -/
def binomMix (f : (V → ℕ) → ℝ) (m : V → ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Fintype.piFinset (fun v => Finset.range (m v + 1)),
    f (fun v => j v + 1) * ∏ v, binomP (m v) (j v) s

/-- Section 5.1: the chain on `{A, B} = {0, 1}` that alternates between the two states. -/
def alt : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then 0 else 1

/-- Section 5.2: the chain on `{A, B} = {0, 1}` that jumps `A → B` with probability `α`,
`B → A` with probability `β`, and otherwise stays where it is. -/
def twoState (α β : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1 - α, α], ![β, 1 - β]]

end HolmesPeres2026


