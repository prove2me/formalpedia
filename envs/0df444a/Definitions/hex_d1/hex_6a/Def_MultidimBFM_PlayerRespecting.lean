-- Prove2me | Definitions.hex_d1.hex_6a.Def_MultidimBFM_PlayerRespecting
-- name    : MultidimBFM_PlayerRespecting
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:29:23.830115+00:00
-- url     : https://prove2.me/theorems/d16a0c3a-f4ad-53b8-86f5-58104b1d9df9
-- title:
--   Player-respecting XOS functions, (PFC(S)), g_prxos, the integrality gap γ and the Section 7 step
-- statement:
--   1. $T\subseteq S$ is **player-respecting** if $T\cap G_i\in\{\emptyset,S\cap G_i\}$ for all $i$; $\mathcal P(S)$ is the family of these (Definition 7.1).
--   2. $\mathrm{LP}^*_{PFC}(S)=\min\sum_{T\in\mathcal P(S)}g(T)x_T$ over $x\ge0$ with $\sum_{T\in\mathcal P(S):e\in T}x_T=1$ for all $e\in S$; $g$ is **player-respecting XOS** if $\mathrm{LP}^*_{PFC}(S)=g(S)$ for every $S$; $g_{prxos}(S):=\mathrm{LP}^*_{PFC}(S)$.
--   3. The integer optimum of (PFC(S)) (integral $x$), the **integrality gap** (integer optimum / LP optimum, $1$ when the LP optimum is $0$) and $\gamma=\max_{S\subseteq U}$ of the gap.
--   4. **Section 7 step 3** (p. 34): $S^*\in\arg\max\{v_{prxos}(S)-\frac{\lambda V_1}{\gamma B}c(S):S\subseteq U_2,\ v_{prxos}(S)\le\lambda V_1/\gamma\}$, with $V_1=V^*_1$ computed with $v$.
--
--   **Formalization Note** The LP and IP optima are infima over nonempty sets ($x=\mathbf 1_{\{S\}}$ is feasible) bounded below by $0$ for $g\ge0$, and are attained. The Section 7 mechanism reuses `xosGenAlloc` (step 2 and 2ndOpt with $v$, $\emptyset$ at $V_1=0$) with this step-3 specification.
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Definition 7.1, p. 33, PDF 34; Lemma 7.2 and §7 mechanism, p. 34, PDF 35

import Mathlib
import Definitions.hex_c8.hex_95.Def_MultidimBFM_XOSGen

namespace MultidimBFM

/-!
# Player-respecting subsets, (PFC(S)), player-respecting XOS functions, `g_prxos`, the
# integrality gap `γ`, and the Section 7 mechanism

Neogi, Pashkovich and Swamy, *Multidimensional Budget-Feasible Mechanism Design*,
arXiv:2508.09367v3, Definition 7.1 (p. 33, PDF 34), Lemma 7.2 (p. 34, PDF 35) and the Section 7
mechanism (p. 34, PDF 35).

**Formalization Note.**
* `P(S)` = player-respecting subsets `T ⊆ S` with `T ∩ G_i ∈ {∅, S ∩ G_i}` for all `i`.
* `pfcOpt g S` = `LP*_PFC(S)` = `min Σ_{T ∈ P(S)} g(T) x_T` over `x ≥ 0` supported on `P(S)` with
  `Σ_{T ∈ P(S), e ∈ T} x_T = 1` for all `e ∈ S`; it is an infimum (`sInf`) of the objective over
  the feasible set, which is nonempty (`x = 1_{S}`) and, for `g ≥ 0`, bounded below by `0`; the LP
  minimum is attained, so the infimum is the paper's optimum.
* `pfcIntOpt g S` is the same minimum over integral `x` (the integer program); the integrality
  gap is `pfcIntOpt / pfcOpt`, with the convention `1` when `pfcOpt = 0` (then the integer optimum
  is also `0` for monotone subadditive `g`). `γ = max_{S ⊆ U}` of the gap (`pfcGamma`).
* The Section 7 mechanism is Algorithm XOS-Gen (`xosGenAlloc`, `V₁ = V*₁` computed with `v`, and
  2ndOpt with `v`) whose step 3 is
  `S* ∈ argmax {v_prxos(S) − (λV₁/(γB)) c(S) : S ⊆ U₂, v_prxos(S) ≤ λV₁/γ}` (`IsSec7Sel`); step 3
  outputs `∅` when `V₁ = 0` (boundary repair, as for XOS-Gen).
-/

open Finset

/-- `T` is a player-respecting subset of `S` (Definition 7.1). -/
def IsPlayerRespecting {n k : ℕ} (owner : Fin n → Fin k) (S T : Finset (Fin n)) : Prop :=
  T ⊆ S ∧ ∀ i, T ∩ G owner i = ∅ ∨ T ∩ G owner i = S ∩ G owner i

/-- `P(S)`, the player-respecting subsets of `S`. -/
noncomputable def prSubsets {n k : ℕ} (owner : Fin n → Fin k) (S : Finset (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact S.powerset.filter (fun T => IsPlayerRespecting owner S T)

/-- Feasibility for (PFC(S)): a player-respecting fractional cover of `S`. -/
def IsPFCFeasible {n k : ℕ} (owner : Fin n → Fin k) (S : Finset (Fin n))
    (x : Finset (Fin n) → ℝ) : Prop :=
  (∀ T, 0 ≤ x T) ∧ (∀ T, T ∉ prSubsets owner S → x T = 0) ∧
    ∀ e ∈ S, ∑ T ∈ (prSubsets owner S).filter (fun T => e ∈ T), x T = 1

/-- `LP*_PFC(S)`, the optimal value of (PFC(S)) for the function `g`. -/
noncomputable def pfcOpt {n k : ℕ} (owner : Fin n → Fin k) (g : Finset (Fin n) → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  sInf ((fun x : Finset (Fin n) → ℝ => ∑ T ∈ prSubsets owner S, g T * x T) ''
    {x | IsPFCFeasible owner S x})

/-- A player-respecting XOS function (Definition 7.1): `LP*_PFC(S) = g(S)` for every `S`. -/
def IsPRXOS {n k : ℕ} (owner : Fin n → Fin k) (g : Finset (Fin n) → ℝ) : Prop :=
  ∀ S, pfcOpt owner g S = g S

/-- `g_prxos(S) := LP*_PFC(S)` (Lemma 7.2). -/
noncomputable def gPrxos {n k : ℕ} (owner : Fin n → Fin k) (g : Finset (Fin n) → ℝ) :
    Finset (Fin n) → ℝ :=
  fun S => pfcOpt owner g S

/-- The optimum of the integer program (PFC(S)) with `x` integral. -/
noncomputable def pfcIntOpt {n k : ℕ} (owner : Fin n → Fin k) (g : Finset (Fin n) → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  sInf ((fun x : Finset (Fin n) → ℕ => ∑ T ∈ prSubsets owner S, g T * (x T : ℝ)) ''
    {x | (∀ T, T ∉ prSubsets owner S → x T = 0) ∧
      ∀ e ∈ S, ∑ T ∈ (prSubsets owner S).filter (fun T => e ∈ T), (x T : ℝ) = 1})

/-- The integrality gap of (PFC(S)) (`1` when the LP optimum is `0`). -/
noncomputable def pfcGap {n k : ℕ} (owner : Fin n → Fin k) (g : Finset (Fin n) → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  if pfcOpt owner g S = 0 then 1 else pfcIntOpt owner g S / pfcOpt owner g S

/-- `γ = max_{S ⊆ U}` (integrality gap of (PFC(S))). -/
noncomputable def pfcGamma {n k : ℕ} (owner : Fin n → Fin k) (g : Finset (Fin n) → ℝ) : ℝ :=
  fmax (univ : Finset (Finset (Fin n))) (pfcGap owner g)

/-- Step 3 of the Section 7 mechanism: whenever `V₁ = V*₁ > 0`, `sel ω c ∈
argmax {v_prxos(S) − (λV₁/(γB)) c(S) : S ⊆ U₂, v_prxos(S) ≤ λV₁/γ}`. -/
def IsSec7Sel {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B lam γ : ℝ) (vprx : Finset (Fin n) → ℝ)
    (sel : Split k → Profile n k → Finset (Fin n)) : Prop :=
  ∀ ω c, InClass C c → 0 < xosGenV1 owner v B c ω →
    IsCDemandMax owner vprx c (U2 owner ω) (lam * xosGenV1 owner v B c ω / (γ * B))
      (lam * xosGenV1 owner v B c ω / γ) (sel ω c)

end MultidimBFM


