-- Prove2me | Definitions.hex_13.hex_2a.Def_WaterFillingMinimax_Adaptive
-- name    : WaterFillingMinimax_Adaptive
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:26:19.302745+00:00
-- url     : https://prove2.me/theorems/132a583c-1f5b-555c-948b-f1d0964ea74a
-- title:
--   Adaptive adversaries, realized trajectories, $\mathrm{OPT}(\mathcal A,E)$, adaptive $\alpha$-regret and Algorithm 4 (repaired)
-- statement:
--   1. An **adaptive request sequence** maps the history of past requests and allocations to the next request. Against a deterministic policy it produces a realized trajectory of requests and allocations, with final load $\mathcal A(E)$ and $\mathrm{OPT}(\mathcal A,E)=\mathrm{OPT}$ of the realized requests. Against a randomized policy these are random.
--   2. An adaptive sequence is in $\mathcal E_{n,m,q}$ if, against every feasible play, its $m$ realized requests are playable and sum to $q$.
--   3. The adaptive costs are $\mathbb E[\alpha f(\mathrm{OPT}(\mathcal A,E))-f(\mathcal A(E))]$ and $\mathbb E[g(\mathcal A(E))-\alpha g(\mathrm{OPT}(\mathcal A,E))]$. The adaptive regret is their supremum over adaptive $E\in\mathcal E_{n,m,q}$ whose cost is integrable.
--   4. (Algorithm 4, repaired) From $S_1=\{i:\tilde\mu_i\ge1\}$, the adversary plays $N'_t=S_t$, $q'_t=\tilde q_t$. It observes the allocation and removes from $S_t$ the $\varphi_t$ nodes with the smallest realized load $\ell^{\mathcal A}_t=\sum_{s\le t}x^{\mathcal A}_s$, using a tie-breaking rule `sel` (`ValidRemoval`).
--
--   **Formalization Note** "Against every feasible play" makes the class independent of the policy. Restricting to integrable costs keeps the expectation genuine (no junk $0$ integral). The printed $\sum_{s\le t}x^{\mathcal A}_t$ is read as $\sum_{s\le t}x^{\mathcal A}_s$.
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, pp. 23-24 (Appendix A.1), p. 25 (Algorithm 4)

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms

/-!
# Adaptive adversaries, adaptive α-regret and Algorithm 4

Banerjee, Deo-Campo Vuong and Kleinberg, *Water-Filling is Universally Minimax Optimal*,
arXiv:2603.26893v1: Appendix A.1 (pp. 23-24, adaptive adversary, realized trajectory, `A(E)`,
`OPT(A, E)`, `c^max_{α,f}(A, E) = E[α f(OPT(A, E)) - f(A(E))]`, adaptive `Reg`), Algorithm 4
(p. 25).

* An adaptive request sequence maps the history `((N_s, q_s), x_s)_{s < t}` to the next request
  `(N_t, q_t)`. Against a deterministic policy `P` it generates the realized trajectory
  (`adaptHist`, `adaptReq`, `adaptLoad`); against a randomized policy `(μ, A)` the trajectory of
  `A ω` is random.
* `InAdaptClass m q E` (the overloaded `E_{n,m,q}` of p. 23): against every feasible play, the
  realized `m` requests are playable (non-empty neighbourhood, positive quantity) and sum to `q`.
* `OPT(A, E)` is `OPT` of the realized request sequence; `A(E)` its realized final load.
* Adaptive costs are Bochner integrals. The adaptive regret is the supremum over adaptive
  sequences in `E_{n,m,q}` for which the cost integrand is integrable (the expectation exists).
* Algorithm 4 (with the boundary repair `S_1 = {i | μ̃_i ≥ 1}`, see Lemma 4) is the adaptive
  sequence `alg4 Ẽ sel`: after `t` rounds, `S_{t+1}` is obtained from `S_1` by removing at every
  past round `s` the `φ_s` nodes of `S_s` with the smallest realized load `ℓ^A_s = Σ_{r ≤ s} x^A_r`;
  `sel` is a tie-breaking rule (`ValidRemoval`: it removes exactly `k` nodes of `S` whose loads are
  at most those of the kept nodes, whenever `k ≤ |S|`).
-/

namespace WaterFillingMinimax

open Finset MeasureTheory

/-- An adaptive request sequence (p. 23): history ↦ next request. -/
abbrev AdaptiveSeq (n : ℕ) := History n → Request n

/-- The history after `k` rounds of the deterministic policy `P` against the adaptive sequence
`adv`. -/
def adaptHist {n : ℕ} (P : PolicyFn n) (adv : AdaptiveSeq n) : ℕ → History n
  | 0 => []
  | k + 1 => adaptHist P adv k ++ [(adv (adaptHist P adv k), P (adaptHist P adv k) (adv (adaptHist P adv k)))]

/-- The realized request sequence `((N_t, q_t))_{t ∈ [m]}` of `P` against `adv`. -/
def adaptReq {n : ℕ} (P : PolicyFn n) (adv : AdaptiveSeq n) (m : ℕ) : Fin m → Request n :=
  fun t => adv (adaptHist P adv t.val)

/-- The realized final load `A(E) = Σ_{t ∈ [m]} x_t` of `P` against `adv`. -/
def adaptLoad {n : ℕ} (P : PolicyFn n) (adv : AdaptiveSeq n) (m : ℕ) : Fin n → ℝ :=
  ∑ t : Fin m, P (adaptHist P adv t.val) (adv (adaptHist P adv t.val))

/-- `E ∈ E_{n,m,q}` for an adaptive sequence (p. 23): against every feasible play the realized
trajectory has `m` playable requests with total quantity `q`. -/
def InAdaptClass {n : ℕ} (m : ℕ) (q : ℝ) (adv : AdaptiveSeq n) : Prop :=
  ∀ P : PolicyFn n, IsPolicy P → InSeqClass q (adaptReq P adv m)

/-- The integrand `α f(OPT(A, E)) - f(A(E))` of the adaptive cost `c^max_{α,f}(A, E)`. -/
noncomputable def adaptIntegrandMax {n : ℕ} {Ω : Type*} (m : ℕ) (α : ℝ) (f : (Fin n → ℝ) → ℝ)
    (A : Ω → PolicyFn n) (adv : AdaptiveSeq n) : Ω → ℝ :=
  fun ω => α * f (OPT (adaptReq (A ω) adv m)) - f (adaptLoad (A ω) adv m)

/-- The integrand `g(A(E)) - α g(OPT(A, E))` of the adaptive cost `c^min_{α,g}(A, E)`. -/
noncomputable def adaptIntegrandMin {n : ℕ} {Ω : Type*} (m : ℕ) (α : ℝ) (g : (Fin n → ℝ) → ℝ)
    (A : Ω → PolicyFn n) (adv : AdaptiveSeq n) : Ω → ℝ :=
  fun ω => g (adaptLoad (A ω) adv m) - α * g (OPT (adaptReq (A ω) adv m))

/-- Adaptive `Reg^max_{(n,m,q),α,f}(A) = sup_{adaptive E ∈ E_{n,m,q}} E[α f(OPT(A, E)) - f(A(E))]`
(p. 24), over the adaptive sequences whose cost integrand is integrable. -/
noncomputable def adaptRegMax {Ω : Type*} [MeasurableSpace Ω] (n m : ℕ) (q α : ℝ)
    (f : (Fin n → ℝ) → ℝ) (μ : Measure Ω) (A : Ω → PolicyFn n) : EReal :=
  ⨆ adv ∈ {adv : AdaptiveSeq n | InAdaptClass m q adv ∧
      Integrable (adaptIntegrandMax m α f A adv) μ},
    ((∫ ω, adaptIntegrandMax m α f A adv ω ∂μ : ℝ) : EReal)

/-- Adaptive `Reg^min_{(n,m,q),α,g}(A) = sup_{adaptive E ∈ E_{n,m,q}} E[g(A(E)) - α g(OPT(A, E))]`
(p. 24), over the adaptive sequences whose cost integrand is integrable. -/
noncomputable def adaptRegMin {Ω : Type*} [MeasurableSpace Ω] (n m : ℕ) (q α : ℝ)
    (g : (Fin n → ℝ) → ℝ) (μ : Measure Ω) (A : Ω → PolicyFn n) : EReal :=
  ⨆ adv ∈ {adv : AdaptiveSeq n | InAdaptClass m q adv ∧
      Integrable (adaptIntegrandMin m α g A adv) μ},
    ((∫ ω, adaptIntegrandMin m α g A adv ω ∂μ : ℝ) : EReal)

/-- Adaptive `Reg^max` of a deterministic policy (one-point probability space). -/
noncomputable def detAdaptRegMax (n m : ℕ) (q α : ℝ) (f : (Fin n → ℝ) → ℝ) (P : PolicyFn n) :
    EReal :=
  adaptRegMax n m q α f (Measure.dirac ()) (fun _ : Unit => P)

/-- Adaptive `Reg^min` of a deterministic policy (one-point probability space). -/
noncomputable def detAdaptRegMin (n m : ℕ) (q α : ℝ) (g : (Fin n → ℝ) → ℝ) (P : PolicyFn n) :
    EReal :=
  adaptRegMin n m q α g (Measure.dirac ()) (fun _ : Unit => P)

/-- A tie-breaking rule for "remove the `k` nodes of `S` with the smallest values of `ℓ`": whenever
`k ≤ |S|` it returns `k` nodes of `S` whose values are at most those of the remaining nodes. -/
def ValidRemoval {n : ℕ} (sel : Finset (Fin n) → ℕ → (Fin n → ℝ) → Finset (Fin n)) : Prop :=
  ∀ (S : Finset (Fin n)) (k : ℕ) (ℓ : Fin n → ℝ), k ≤ S.card →
    sel S k ℓ ⊆ S ∧ (sel S k ℓ).card = k ∧ ∀ i ∈ sel S k ℓ, ∀ j ∈ S \ sel S k ℓ, ℓ i ≤ ℓ j

/-- The realized load `ℓ_s = Σ_{r ≤ s} x_r` after the first `s` rounds of a history. -/
def histLoadPrefix {n : ℕ} (h : History n) (s : ℕ) : Fin n → ℝ :=
  histLoad (h.take s)

/-- The sets `S` of Algorithm 4 along a history `h`: `alg4S Ẽ sel h 0 = S_1 = {i | μ̃_i ≥ 1}`
(repaired; printed `[n]`) and `alg4S Ẽ sel h (s+1) = S_{s+2}` is `S_{s+1}` minus the
`φ_{s+1}` nodes removed by `sel` at the realized load `ℓ_{s+1}`. -/
def alg4S {n m : ℕ} (Et : Fin m → Request n)
    (sel : Finset (Fin n) → ℕ → (Fin n → ℝ) → Finset (Fin n)) (h : History n) :
    ℕ → Finset (Fin n)
  | 0 => univ.filter (fun i => 0 < lastNbr Et i)
  | s + 1 =>
    alg4S Et sel h s \ sel (alg4S Et sel h s) (phi Et (s + 1)) (histLoadPrefix h (s + 1))

/-- Algorithm 4 (p. 25) as an adaptive sequence: after a history of `t < m` rounds it plays
`N'_{t+1} = S_{t+1}`, `q'_{t+1} = q̃_{t+1}` (0-based round `t`); after `m` rounds it is never
consulted (the value `(∅, 0)` is irrelevant). -/
def alg4 {n m : ℕ} (Et : Fin m → Request n)
    (sel : Finset (Fin n) → ℕ → (Fin n → ℝ) → Finset (Fin n)) : AdaptiveSeq n :=
  fun h => if hlt : h.length < m then ⟨alg4S Et sel h h.length, (Et ⟨h.length, hlt⟩).q⟩
    else ⟨∅, 0⟩

end WaterFillingMinimax


