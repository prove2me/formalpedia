-- Prove2me | Definitions.hex_2b.hex_84.Def_InterdepComplexity_SignalClasses
-- name    : InterdepComplexity_SignalClasses
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:07:46.824825+00:00
-- url     : https://prove2.me/theorems/2b84573b-7ee4-52b6-bebf-0bc5f0143ea9
-- title:
--   Monotone, strictly monotone, $\alpha$-single-crossing and SOS value and cost functions
-- statement:
--   With $(t,s_{-j})$ the profile $s$ with coordinate $j$ set to $t$:
--   - **Non-decreasing values** (p. 4): $v_i(t,s_{-j})\le v_i(t',s_{-j})$ for all $i,j,s$ and $t\le t'$; **non-increasing costs**: $\ge$. Strict versions with $t<t'$.
--   - **$\alpha$-single crossing** (Definition 4.13): values $\alpha(v_i(\tilde s_i,s_{-i})-v_i(s))\ge v_j(\tilde s_i,s_{-i})-v_j(s)$, costs $\alpha(c_i(\tilde s_i,s_{-i})-c_i(s))\le c_j(\tilde s_i,s_{-i})-c_j(s)$, for all $i$, $s$, $\tilde s_i\ge s_i$, $j\ne i$.
--   - **SOS** (Section 5.1): for all $i,j$, $t\le t'$ and $s_{-j}\le s'_{-j}$ componentwise, values $v_i(t',s_{-j})-v_i(t,s_{-j})\ge v_i(t',s'_{-j})-v_i(t,s'_{-j})$; costs $c_i(t,s_{-j})-c_i(t',s_{-j})\ge c_i(t,s'_{-j})-c_i(t',s'_{-j})$.
--
--   **Formalization Note** The paper's SOS takes $\Delta=t'-t\ge1$; $\Delta=0$ only adds $0\ge0$.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, p. 4, Definition 4.13 (p. 21), Section 5.1 (p. 27)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model

namespace InterdepComplexity

/-!
# Monotone, single-crossing and SOS value and cost functions

Loiseau, Mauras and Xu, *Complexity of Auctions with Interdependence*, arXiv:2603.18668v1:
non-decreasing values / non-increasing costs (Section 2, p. 4, PDF 5), α-single crossing
(Definition 4.13, p. 21, PDF 22), submodularity over signals (SOS, Section 5.1, p. 27, PDF 28).

**Formalization Note.**
* Signals are 0-based (`Fin k`); the order on signals is the order of `Fin k`. The profile
  `(t, s_{-j})` is `Function.update s j t`.
* Monotone (p. 4): `v_i(s_j, s_{-j}) ≤ v_i(s_j + 1, s_{-j})` for all `i, j, s_{-j}`; stated
  equivalently for every pair `t ≤ t'`. Costs: `≥`. "Increasing" with strict inequality is
  `IsStrictlyIncreasing` (resp. `IsStrictlyDecreasing` for costs).
* α-single crossing (Definition 4.13): for every `i`, `s`, `s̃_i ≥ s_i` and `j ≠ i`,
  values: `α (v_i(s̃_i, s_{-i}) − v_i(s)) ≥ v_j(s̃_i, s_{-i}) − v_j(s)`;
  costs: `α (c_i(s̃_i, s_{-i}) − c_i(s)) ≤ c_j(s̃_i, s_{-i}) − c_j(s)`.
* SOS: for all `i, j`, signals `s_j ≤ s_j + Δ` and `s_{-j} ≤ s'_{-j}` componentwise,
  values: `v_i(s_j+Δ, s_{-j}) − v_i(s_j, s_{-j}) ≥ v_i(s_j+Δ, s'_{-j}) − v_i(s_j, s'_{-j})`;
  costs: `c_i(s_j, s_{-j}) − c_i(s_j+Δ, s_{-j}) ≥ c_i(s_j, s'_{-j}) − c_i(s_j+Δ, s'_{-j})`.
  The paper takes `Δ ∈ [k]` (`Δ ≥ 1`); `Δ = 0` adds only the trivial `0 ≥ 0`, so the pair
  `t ≤ t'` (`t = s_j`, `t' = s_j + Δ`) expresses the same condition. `s_{-j}`, `s'_{-j}` are the
  other coordinates of two profiles `s`, `s'` whose `j`-th coordinate is overwritten.
-/

/-- Non-decreasing value functions (p. 4): raising any agent's signal never lowers any value. -/
def IsNondecreasing {n k : ℕ} (v : Fin n → Profile n k → ℝ) : Prop :=
  ∀ (i j : Fin n) (s : Profile n k) (t t' : Fin k), t ≤ t' →
    v i (Function.update s j t) ≤ v i (Function.update s j t')

/-- Non-increasing cost functions (p. 4): raising any agent's signal never raises any cost. -/
def IsNonincreasing {n k : ℕ} (c : Fin n → Profile n k → ℝ) : Prop :=
  ∀ (i j : Fin n) (s : Profile n k) (t t' : Fin k), t ≤ t' →
    c i (Function.update s j t') ≤ c i (Function.update s j t)

/-- Strictly increasing value functions: raising any agent's signal strictly raises every value. -/
def IsStrictlyIncreasing {n k : ℕ} (v : Fin n → Profile n k → ℝ) : Prop :=
  ∀ (i j : Fin n) (s : Profile n k) (t t' : Fin k), t < t' →
    v i (Function.update s j t) < v i (Function.update s j t')

/-- Strictly decreasing cost functions: raising any agent's signal strictly lowers every cost. -/
def IsStrictlyDecreasing {n k : ℕ} (c : Fin n → Profile n k → ℝ) : Prop :=
  ∀ (i j : Fin n) (s : Profile n k) (t t' : Fin k), t < t' →
    c i (Function.update s j t') < c i (Function.update s j t)

/-- Definition 4.13 (adapted from [Ede+18]), value setting: `α`-single crossing. -/
def IsSingleCrossingValues {n k : ℕ} (α : ℝ) (v : Fin n → Profile n k → ℝ) : Prop :=
  ∀ (i : Fin n) (s : Profile n k) (t : Fin k), s i ≤ t → ∀ j : Fin n, j ≠ i →
    v j (Function.update s i t) - v j s ≤ α * (v i (Function.update s i t) - v i s)

/-- Definition 4.13 (adapted from [Ede+18]), cost setting: `α`-single crossing. -/
def IsSingleCrossingCosts {n k : ℕ} (α : ℝ) (c : Fin n → Profile n k → ℝ) : Prop :=
  ∀ (i : Fin n) (s : Profile n k) (t : Fin k), s i ≤ t → ∀ j : Fin n, j ≠ i →
    α * (c i (Function.update s i t) - c i s) ≤ c j (Function.update s i t) - c j s

/-- Submodularity over signals (SOS, Section 5.1, p. 27) of value functions. -/
def IsSOSValues {n k : ℕ} (v : Fin n → Profile n k → ℝ) : Prop :=
  ∀ (i j : Fin n) (t t' : Fin k), t ≤ t' → ∀ s s' : Profile n k, (∀ l, l ≠ j → s l ≤ s' l) →
    v i (Function.update s' j t') - v i (Function.update s' j t) ≤
      v i (Function.update s j t') - v i (Function.update s j t)

/-- Submodularity over signals (SOS, Section 5.1, p. 27) of cost functions. -/
def IsSOSCosts {n k : ℕ} (c : Fin n → Profile n k → ℝ) : Prop :=
  ∀ (i j : Fin n) (t t' : Fin k), t ≤ t' → ∀ s s' : Profile n k, (∀ l, l ≠ j → s l ≤ s' l) →
    c i (Function.update s' j t) - c i (Function.update s' j t') ≤
      c i (Function.update s j t) - c i (Function.update s j t')

end InterdepComplexity


