-- Prove2me | Definitions.hex_72.hex_d7.Def_BramsonQueueing_FIFOKelly_QNEq
-- name    : BramsonQueueing_FIFOKelly_QNEq
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:35:45.230601+00:00
-- url     : https://prove2.me/theorems/72d7a494-8274-4256-abd3-b1b9a1ff9173
-- title:
--   Pathwise queueing network equations and renewal quantities
-- statement:
--   Vocabulary for the pathwise analysis of the HL queueing network process of Bramson, *Stability of Queueing Networks*, §4.1 and §4.3.
--
--   For a network $N$, an initial point $x$ of the state space and a sample point $\omega$:
--
--   1. $\mathrm{stateAt}(t)$ is the ordered-job state of the process started at $x$, at real time $t\ge0$ (negative times are read as $0$), and $\mathrm{nsize}(x)=|x|=|z|+|u|+|v|$ is the size (4.3) of a point.
--   2. $E_k(t)=\mathrm{externalAt}(t,k)$ and $D_k(t)=\mathrm{departedAt}(t,k)$ are the numbers of external arrivals to, and service completions at, class $k$ during $[0,t]$, read off the counters of the event trace.
--   3. The arrival epochs of class $k$ are $\mathrm{arrivalEpoch}(0)=0$ and, for $n\ge1$,
--   $$\mathrm{arrivalEpoch}(n)=u_k+\sum_{i<n-1}\xi_k(i),$$
--   where $u_k$ is the initial residual interarrival time and $\xi_k(i)$ are the interarrival draws.
--   4. $\mathrm{QNEquations}(N,x,\omega)$ collects the queueing network equations (4.42)–(4.47) in pathwise form: the process starts at $x$; for every $t\ge0$ and class $k$,
--   $$Z_k(t)=Z_k(0)+E_k(t)+\sum_\ell \Phi^\ell_k(D_\ell(t))-D_k(t),$$
--   where $\Phi^\ell_k(n)$ counts routings from $\ell$ to $k$ among the first $n$ routing draws; the external count is bracketed by the arrival epochs, $\mathrm{arrivalEpoch}(E_k(t))\le t<\mathrm{arrivalEpoch}(E_k(t)+1)$, with residual interarrival time $u_k(t)=\mathrm{arrivalEpoch}(E_k(t)+1)-t$ (and $E_k\equiv0$ when $\alpha_k=0$); the cumulative service effort $T_k(t)$ satisfies $V_k(D_k(t))\le T_k(t)<V_k(D_k(t)+1)$, where $V_k(n)$ is the total service requirement of the first $n$ class-$k$ jobs (initial residual included); $T_k(t)=V_k(D_k(t))$ when class $k$ is empty; and the residual service time of a nonempty class is $v_k(t)=V_k(D_k(t)+1)-T_k(t)$.
--   5. $\mathrm{renewalCount}(\xi,t)=\#\{n\ge1:\xi_0+\dots+\xi_{n-1}\le t\}$ and $\mathrm{renewalMax}(\xi,t)=\sup\{\xi_n:\xi_0+\dots+\xi_{n-1}\le t\}$, both valued in $[0,\infty]$.
--
--   These objects let the fluid-limit and drift arguments of §4.3–4.4 be stated without re-deriving the event dynamics.
--
--   **Formalization Note** All counts are natural numbers read at the trace's `eventIndex`; renewal quantities are extended nonnegative reals, so no finiteness is presupposed.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950 (2008), §4.1 (state, (4.3)), §4.3 equations (4.42)-(4.47); Lemma 4.13 (renewal quantities)

import Definitions.hex_e3.hex_a8.Def_BramsonQueueing_FIFOKelly_Limits

namespace BramsonQueueing.FIFOKelly

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

/-- The state of the network process started at `x`, at real time `t` (negative times are read as `0`). -/
noncomputable def stateAt {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (x : S) (ω : Ω) (t : ℝ) : RawState K :=
  (N.coordinates (N.process.path x (Real.toNNReal t) ω)).val

/-- The size `|x|` of a point of the state space. -/
noncomputable def nsize {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (x : S) : ℝ :=
  stateSize (N.coordinates x).val

/-- Number of external arrivals to class `k` by time `t` (event counter of the trace). -/
noncomputable def externalAt {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (x : S) (ω : Ω) (t : ℝ) (k : Fin K) : ℕ :=
  ((N.trace x ω).counters (eventIndex (N.trace x ω) t)).external k

/-- Number of service completions (departures) of class `k` by time `t`. -/
noncomputable def departedAt {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (x : S) (ω : Ω) (t : ℝ) (k : Fin K) : ℕ :=
  ((N.trace x ω).counters (eventIndex (N.trace x ω) t)).departed k

/-- Epoch of the `n`-th external arrival to class `k` (`n ≥ 1`): the initial residual
`u_k` plus the first `n - 1` interarrival draws; the `0`-th epoch is `0`. -/
noncomputable def arrivalEpoch {K : ℕ} {Ω : Type} (U : Primitives K Ω) (ω : Ω)
    (x : RawState K) (k : Fin K) (n : ℕ) : ℝ :=
  if n = 0 then 0 else x.u k + ∑ i ∈ Finset.range (n - 1), U.draw 0 k i ω

/-- The pathwise queueing network equations satisfied by the event trace. -/
def QNEquations {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (x : S) (ω : Ω) : Prop :=
  stateAt N x ω 0 = (N.coordinates x).val ∧
  ∀ t : ℝ, 0 ≤ t → ∀ k : Fin K,
    ((queueCount (stateAt N x ω t) k : ℝ) =
        (queueCount (N.coordinates x).val k : ℝ) + (externalAt N x ω t k : ℝ) +
        (∑ l, (routingCount N.primitives ω l k (departedAt N x ω t l) : ℝ)) -
        (departedAt N x ω t k : ℝ)) ∧
    (0 < N.parameters.data.lam k →
      arrivalEpoch N.primitives ω (N.coordinates x).val k (externalAt N x ω t k) ≤ t ∧
      t < arrivalEpoch N.primitives ω (N.coordinates x).val k (externalAt N x ω t k + 1) ∧
      (stateAt N x ω t).u k =
        arrivalEpoch N.primitives ω (N.coordinates x).val k (externalAt N x ω t k + 1) - t) ∧
    (¬ 0 < N.parameters.data.lam k → externalAt N x ω t k = 0) ∧
    (cumulativeService N.primitives ω (N.coordinates x).val k (departedAt N x ω t k) ≤
        (networkPaths N x ω).T t k ∧
      (networkPaths N x ω).T t k <
        cumulativeService N.primitives ω (N.coordinates x).val k (departedAt N x ω t k + 1)) ∧
    (queueCount (stateAt N x ω t) k = 0 →
      (networkPaths N x ω).T t k =
        cumulativeService N.primitives ω (N.coordinates x).val k (departedAt N x ω t k)) ∧
    (0 < queueCount (stateAt N x ω t) k →
      (stateAt N x ω t).v k =
        cumulativeService N.primitives ω (N.coordinates x).val k (departedAt N x ω t k + 1) -
          (networkPaths N x ω).T t k)

/-- Renewal count: the number of `n ≥ 1` with `ξ₀ + ⋯ + ξ_{n-1} ≤ t`. -/
noncomputable def renewalCount (ξ : ℕ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, if ∑ i ∈ Finset.range (n + 1), ξ i ≤ t then 1 else 0

/-- Largest draw `ξ_n` among those started by time `t`, i.e. with `ξ₀ + ⋯ + ξ_{n-1} ≤ t`. -/
noncomputable def renewalMax (ξ : ℕ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, if ∑ i ∈ Finset.range n, ξ i ≤ t then ENNReal.ofReal (ξ n) else 0

end BramsonQueueing.FIFOKelly


