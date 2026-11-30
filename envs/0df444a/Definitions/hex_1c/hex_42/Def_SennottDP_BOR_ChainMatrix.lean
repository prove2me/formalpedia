-- Prove2me | Definitions.hex_1c.hex_42.Def_SennottDP_BOR_ChainMatrix
-- name    : SennottDP_BOR_ChainMatrix
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T08:28:47.595847+00:00
-- url     : https://prove2.me/theorems/1c42780f-3cff-5fb0-834c-885b9f5b95a6
-- title:
--   Taboo transition matrices of the chain induced by a stationary policy
-- statement:
--   Matrix notation for the Markov chain induced by a randomized stationary policy $d$ (Sennott 1999, Appendix C.1–C.2, pp. 292–301, taboo probabilities and first passages).
--
--   For a set $G$ of states,
--
--   1. $\mathrm{kerG}(d,G)_{kj}=P_{kj}(d)=\sum_a d(a\mid k)P_{kj}(a)$ if $j\notin G$ and $0$ if $j\in G$: the transition matrix of the chain killed on entering $G$ (for $G=\emptyset$ the transition matrix $P(d)$ itself);
--   2. $\mathrm{pw}(p)$ the matrix powers $p^{(0)}=I$, $p^{(t+1)}=p^{(t)}p$; with $p=\mathrm{kerG}(d,G)$ this is the taboo probability ${}_GP^{(t)}_{ij}$ of moving from $i$ to $j$ in $t$ steps while avoiding $G$ at times $1,\dots,t$;
--   3. $C(k,d)=\sum_{a\in A_k} d(a\mid k)C(k,a)$, the expected one-step cost in state $k$;
--   4. $\mathrm{sv}(d,G,i,t)=\sum_j {}_GP^{(t)}_{ij}=P_d(T>t\mid X_0=i)$, where $T$ is the first passage time to $G$;
--   5. $\mathrm{fh}(d,G,i,t,j)=P_d(T=t,\,X_t=j\mid X_0=i)$ $(t\ge1,\ j\in G)$ and $\mathrm{fp}(d,G,i,t)=P_d(T=t\mid X_0=i)$.
--
--   These matrix expressions are used to prove first-passage and renewal facts for chains induced by stationary policies; their agreement with the history-based quantities of `Def_SennottDP_BOR_FirstPassage` is the theorem `SennottDP.BOR.chain_bridges`.
-- source:
--   Sennott, Stochastic Dynamic Programming and the Control of Queueing Systems (Wiley, 1999), Appendix C.1-C.2, pp. 292-301 (taboo probabilities, first passage times)

import Mathlib
import Definitions.hex_56.hex_9f.Def_SennottDP_BOR_Assumptions

open scoped ENNReal NNReal

namespace SennottDP.BOR

variable {S : Type} [Countable S] {Act : Type}

open Classical in
/-- The one-step transition matrix of the Markov chain induced by a randomized stationary policy
`d`, killed on entering `G`: `kerG d G k j = P_{kj}(d) = ∑_a d(a | k) P_{kj}(a)` if `j ∉ G`, and
`0` if `j ∈ G`. With `G = ∅` it is the transition matrix `P(d)` itself. -/
noncomputable def kerG {M : SennottDP.Discounted.MDC S Act} (d : RandStationaryPolicy M) (G : Set S)
    (k j : S) : ℝ≥0∞ :=
  if j ∈ G then 0 else ∑' a, d.dist k a * M.P k a j

open Classical in
/-- Matrix powers: `pw p 0 = I` and `pw p (t+1) i j = ∑_k pw p t i k * p k j`. With
`p = kerG d G` this is the taboo probability `_G P^{(t)}_{ij}` of going from `i` to `j` in `t`
steps while avoiding `G` at times `1, …, t`. -/
noncomputable def pw (p : S → S → ℝ≥0∞) : ℕ → S → S → ℝ≥0∞
  | 0, i, j => if i = j then 1 else 0
  | t+1, i, j => ∑' k, pw p t i k * p k j

/-- The expected one-step cost `C(k, d) = ∑_{a ∈ A_k} d(a | k) C(k, a)` under `d` in state `k`. -/
noncomputable def cst {M : SennottDP.Discounted.MDC S Act} (d : RandStationaryPolicy M) (k : S) :
    ℝ≥0∞ :=
  ∑ a ∈ M.A k, d.dist k a * (M.C k a : ℝ≥0∞)

/-- The survival probability `P_d(T > t | X_0 = i)` of the first passage time `T` to `G`. -/
noncomputable def sv {M : SennottDP.Discounted.MDC S Act} (d : RandStationaryPolicy M) (G : Set S)
    (i : S) (t : ℕ) : ℝ≥0∞ :=
  ∑' j, pw (kerG d G) t i j

open Classical in
/-- `P_d(T = t, X_t = j | X_0 = i)` for the first passage time `T` to `G` (zero for `t = 0`). -/
noncomputable def fh {M : SennottDP.Discounted.MDC S Act} (d : RandStationaryPolicy M) (G : Set S)
    (i : S) : ℕ → S → ℝ≥0∞
  | 0, _ => 0
  | t+1, j => if j ∈ G then ∑' k, pw (kerG d G) t i k * kerG d ∅ k j else 0

/-- `P_d(T = t | X_0 = i)` for the first passage time `T` to `G`. -/
noncomputable def fp {M : SennottDP.Discounted.MDC S Act} (d : RandStationaryPolicy M) (G : Set S)
    (i : S) (t : ℕ) : ℝ≥0∞ :=
  ∑' j, fh d G i t j

end SennottDP.BOR


