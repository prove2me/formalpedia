-- Prove2me | Definitions.hex_b2.hex_af.Def_SubmodGAPRandOrder_Matching
-- name    : SubmodGAPRandOrder_Matching
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:51.36361+00:00
-- url     : https://prove2.me/theorems/b2afd085-5a73-51e8-bf63-662dae6524ea
-- title:
--   Submodular secretary matching, fractional matchings, Algorithm 3 (SubMatching) and f_n(t)
-- statement:
--   An **instance** is a bipartite graph with online vertices $U=[n]$, offline vertices $V=[p]$ and edges $E\subseteq U\times V$, with a normalized monotone submodular $f$ on edge sets.
--   - A **matching** is a set of edges of $E$ covering each vertex at most once; $f(M^*(Q))$ is the best value of a matching whose online ends lie in $Q$ and $f(M^*)=f(M^*(U))$.
--   - A **fractional matching on $Q\cup V$** is $x\ge0$ supported on edges of $E$ with online end in $Q$, with $\sum_v x_{u,v}\le1$ and $\sum_u x_{u,v}\le1$.
--   - Matching subroutines, locality (the output depends only on the edges at $Q$ and on $f$ on sets of pairs with online end in $Q$), the $\beta$-approximation $\mathbb E[F(\tilde x(Q))]\ge\beta f(M^*(Q))$ and the $\rho$-approximation for the fractional relaxation are as for the assignment problem.
--   - **Algorithm 3** with sampling length $t$ (the paper uses $t=\lfloor n/e^{2-\sqrt2}\rfloor$): in round $\ell>t$ it draws $v(\ell)=v$ with probability $\tilde x_{\pi(\ell),v}(Q_\ell)$ (none with the remaining probability) and adds $e(\ell)=(\pi(\ell),v(\ell))$ to $M$ if $v(\ell)$ is not yet covered by $M$. The tentative edge sets $\{e(\ell)\}$ and $E(\ell+)$ are those of the assignment problem with agents replaced by offline vertices.
--   - $f_n(t)=\frac tn\sum_{\ell=t+1}^n\frac1{\ell-1}\Big(1-\sum_{k=t+1}^{\ell-1}\frac1{k-1}\Big)$.
--
--   **Formalization Note** $f$ is given on all sets of pairs $U\times V$ (normalized, monotone, submodular); every such function on $2^E$ extends this way by $S\mapsto f(S\cap E)$, and only its values on edge sets are used.
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Section 4, pp. 14–15; Algorithm 3, p. 15; Lemma A.2, p. 19

import Mathlib
import Definitions.hex_dc.hex_e9.Def_ForestRoundingNSW_Rounding_SetFunctions
import Definitions.hex_c2.hex_5e.Def_SubmodGAPRandOrder_RandomOrder
import Definitions.hex_62.hex_a8.Def_SubmodGAPRandOrder_Algorithms

namespace SubmodGAPRandOrder

/-!
# The submodular secretary matching problem and Algorithm 3 (SubMatching)

Klimm and Knaack, *Submodular Welfare Maximization with Budget Constraints in the Random-Order
Model*, arXiv:2606.22520v1, Section 4: the problem (p. 14), Algorithm 3 and its analysis notation
(p. 15).

**Formalization Note.**
* The bipartite graph is `G = (U ∪ V, E)` with online vertices `U = Fin n`, offline vertices
  `V = Fin p` and edge set `E ⊆ U × V` (a `Finset (Fin n × Fin p)`).
* The objective `f : 2^E → ℝ` is given as a set function on all of `Finset (Fin n × Fin p)` that
  is normalized, monotone and submodular (`ForestRoundingNSW.Rounding.IsNMS`). Every normalized
  monotone submodular `f` on `2^E` arises this way (extend it by `S ↦ f(S ∩ E)`), and every
  quantity below only evaluates `f` on sets of edges, so this is an encoding of the paper's `f`.
* A matching is a set of edges of `E` covering every vertex at most once; `optMatchOn G Q` is
  `f(M*(Q))`, the best value of a matching all of whose edges have their online end in `Q`, and
  `optMatch G = f(M*)` (attained, a `Finset.sup'` over a nonempty finite set: `∅`).
* A fractional matching on `Q_ℓ ∪ V` is `x ≥ 0` supported on edges of `E` with online end in
  `Q_ℓ`, with `∑_v x_{u,v} ≤ 1` for every `u` and `∑_u x_{u,v} ≤ 1` for every `v`.
* Subroutines, locality and the β-approximation are as for the assignment problem
  (`Def_SubmodGAPRandOrder_Subroutine`): `msub G Q` is the law of `x̃(Q)`; it may depend only on
  the edges incident to `Q` and on `f` on sets of pairs with online end in `Q` (p. 14: the
  algorithm "observes its incident edges and may query the function `f` for sets
  `A ⊆ {(u,v) ∈ {π(1),…,π(ℓ)} × V}`"); `IsMatchApproxSubroutine msub β` asks for feasible outputs
  and `E[F(x̃(Q))] ≥ β f(M*(Q))` (the paper's `F(x̃(Q)) ≥ β f(M*(Q))`, used only in expectation).
* Algorithm 3 with sampling length `t` (the paper fixes `t = ⌊n/e^{2−√2}⌋`, `matchThreshold n`):
  in round `ℓ = k + 1 > t`, `v(ℓ)` is drawn with `P[v(ℓ) = v] = x̃_{π(ℓ),v}(Q_ℓ)` (`none` = the
  paper's `0`), and `e(ℓ) = (π(ℓ), v(ℓ))` is added to `M` if `v(ℓ)` is not covered by `M`.
* `fBound n t` is the function `f_n(t)` of the proof of Lemma A.2 (p. 19); for `n = 0` it is `0`
  (real `x/0 = 0`), a case covered by the `o(1)` term wherever it is used. For `k = 1` (only when
  `t = 0`) the term `1/(k−1)` is `1/0 = 0`.
* The
  tentative edge `{e(ℓ)}` (or `∅`) of round `ℓ` is `tentSet t π o k` of the assignment problem
  (with agents replaced by offline vertices), so `E(ℓ+) = yAfter t π o ℓ` and `{e(ℓ)} = yAt t π o ℓ`.
-/

/-- An instance of the submodular secretary matching problem (p. 14): a bipartite graph with
online vertices `Fin n`, offline vertices `Fin p`, edges `E`, and a normalized monotone
submodular objective `f` on edge sets. -/
structure MatchingInstance (n p : ℕ) where
  /-- The edge set `E ⊆ U × V`. -/
  E : Finset (Fin n × Fin p)
  /-- The objective `f`. -/
  f : Finset (Fin n × Fin p) → ℝ
  /-- `f` is normalized, monotone and submodular. -/
  f_nms : ForestRoundingNSW.Rounding.IsNMS f

namespace MatchingInstance

variable {n p : ℕ}

/-- `M` is a matching of `G`: a set of edges of `G` covering each vertex at most once. -/
def IsMatching (G : MatchingInstance n p) (M : Finset (Fin n × Fin p)) : Prop :=
  M ⊆ G.E ∧ (∀ u, (M.filter (fun e => e.1 = u)).card ≤ 1) ∧
    ∀ v, (M.filter (fun e => e.2 = v)).card ≤ 1

/-- A matching whose edges all have their online end in `Q`. -/
def IsMatchingOn (G : MatchingInstance n p) (Q : Finset (Fin n)) (M : Finset (Fin n × Fin p)) :
    Prop :=
  G.IsMatching M ∧ ∀ e ∈ M, e.1 ∈ Q

/-- The empty set is a matching on every `Q`. -/
theorem isMatchingOn_empty (G : MatchingInstance n p) (Q : Finset (Fin n)) :
    G.IsMatchingOn Q ∅ := by
  refine ⟨⟨Finset.empty_subset _, fun u => by simp, fun v => by simp⟩, by simp⟩

open Classical in
/-- `f(M*(Q))`: the best value of a matching with online ends in `Q`. -/
noncomputable def optMatchOn (G : MatchingInstance n p) (Q : Finset (Fin n)) : ℝ :=
  (Finset.univ.filter (fun M => G.IsMatchingOn Q M)).sup'
    ⟨∅, by simpa using G.isMatchingOn_empty Q⟩ G.f

/-- `f(M*)`: the value of an optimal matching. -/
noncomputable def optMatch (G : MatchingInstance n p) : ℝ :=
  G.optMatchOn Finset.univ

/-- A fractional matching on `Q ∪ V`. -/
def FracMatchingOn (G : MatchingInstance n p) (Q : Finset (Fin n)) (x : Fin n × Fin p → ℝ) :
    Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ e, (e ∉ G.E ∨ e.1 ∉ Q) → x e = 0) ∧
    (∀ u, ∑ v, x (u, v) ≤ 1) ∧ ∀ v, ∑ u, x (u, v) ≤ 1

/-- `max {F(x) : x a fractional matching on Q ∪ V}` (multilinear extension of `f`). -/
noncomputable def relaxMatchOptOn (G : MatchingInstance n p) (Q : Finset (Fin n)) : ℝ :=
  sSup ((fun x => NonmonotoneSubmod.Shared.F G.f x) '' {x | G.FracMatchingOn Q x})

end MatchingInstance

variable {n p : ℕ}

/-- A (possibly randomized) matching subroutine: the law of `x̃(Q)` for the revealed set `Q`. -/
abbrev MatchSubroutine (n p : ℕ) : Type :=
  MatchingInstance n p → Finset (Fin n) → PMF (Fin n × Fin p → ℝ)

/-- `G` and `G'` look the same after revealing `Q`: same edges at `Q`, same `f` on sets of pairs
with online end in `Q`. -/
def MatchAgreeOn (G G' : MatchingInstance n p) (Q : Finset (Fin n)) : Prop :=
  (∀ e : Fin n × Fin p, e.1 ∈ Q → (e ∈ G.E ↔ e ∈ G'.E)) ∧
    ∀ S : Finset (Fin n × Fin p), (∀ e ∈ S, e.1 ∈ Q) → G.f S = G'.f S

/-- The matching subroutine only uses the revealed information. -/
def IsMatchLocal (msub : MatchSubroutine n p) : Prop :=
  ∀ (G G' : MatchingInstance n p) (Q : Finset (Fin n)), MatchAgreeOn G G' Q → msub G Q = msub G' Q

/-- A fractional `β`-approximate matching subroutine (p. 15). -/
def IsMatchApproxSubroutine (msub : MatchSubroutine n p) (β : ℝ) : Prop :=
  IsMatchLocal msub ∧ ∀ (G : MatchingInstance n p) (Q : Finset (Fin n)),
    (∀ x ∈ (msub G Q).support, G.FracMatchingOn Q x) ∧
      β * G.optMatchOn Q ≤ pmfExpect (msub G Q) (NonmonotoneSubmod.Shared.F G.f)

/-- A subroutine that is a `ρ`-approximation for the fractional matching relaxation on `Q`. -/
def IsMatchRelaxApproxSubroutine (msub : MatchSubroutine n p) (ρ : ℝ) : Prop :=
  IsMatchLocal msub ∧ ∀ (G : MatchingInstance n p) (Q : Finset (Fin n)),
    (∀ x ∈ (msub G Q).support, G.FracMatchingOn Q x) ∧
      ρ * G.relaxMatchOptOn Q ≤ pmfExpect (msub G Q) (NonmonotoneSubmod.Shared.F G.f)

/-- The law of `v(ℓ)` in round `ℓ = k + 1` of Algorithm 3 with sampling length `t`. -/
noncomputable def matchDraw (G : MatchingInstance n p) (msub : MatchSubroutine n p) (t : ℕ)
    (π : Equiv.Perm (Fin n)) (k : Fin n) : PMF (Option (Fin p)) :=
  if t ≤ k.val then
    (msub G (revealed π (k.val + 1))).bind (fun x => selectOpt (fun v => x (π k, v)))
  else PMF.pure none

/-- The law of a run `(π, X, v)` of Algorithm 3 (the coin `X` is not used). -/
noncomputable def matchRunDist (G : MatchingInstance n p) (msub : MatchSubroutine n p) (t : ℕ) :
    PMF (Run n (Fin p)) :=
  runDist (fun π k => matchDraw G msub t π k)

/-- The sampling length `⌊n/e^{2−√2}⌋` of Algorithm 3. -/
noncomputable def matchThreshold (n : ℕ) : ℕ :=
  ⌊(n : ℝ) / Real.exp (2 - Real.sqrt 2)⌋₊

/-- One round of Algorithm 3: add `e(ℓ) = (π(ℓ), v(ℓ))` if `v(ℓ)` is not covered by `M`. -/
def alg3Step (t : ℕ) (π : Equiv.Perm (Fin n)) (o : Fin n → Option (Fin p))
    (M : Finset (Fin n × Fin p)) (k : Fin n) : Finset (Fin n × Fin p) :=
  match tentAgent t o k with
  | some v => if ∀ e ∈ M, e.2 ≠ v then insert (π k, v) M else M
  | none => M

/-- The matching `M` of Algorithm 3 after the first `s` rounds. -/
def alg3State (t : ℕ) (π : Equiv.Perm (Fin n)) (o : Fin n → Option (Fin p)) :
    ℕ → Finset (Fin n × Fin p)
  | 0 => ∅
  | s + 1 => if h : s < n then alg3Step t π o (alg3State t π o s) ⟨s, h⟩ else alg3State t π o s

/-- The output matching `M` of Algorithm 3 on the run `r`. -/
def alg3Out (t : ℕ) (r : Run n (Fin p)) : Finset (Fin n × Fin p) :=
  alg3State t r.1 r.2.2 n

/-- The function `f_n(t) = (t/n) ∑_{ℓ=t+1}^{n} (1/(ℓ−1)) (1 − ∑_{k=t+1}^{ℓ−1} 1/(k−1))` of
Lemma A.1 and the proof of Lemma A.2 (pp. 18–19), with real division. -/
noncomputable def fBound (n t : ℕ) : ℝ :=
  ((t : ℝ) / n) * ∑ ℓ ∈ Finset.Icc (t + 1) n,
    (1 / ((ℓ : ℝ) - 1)) * (1 - ∑ k ∈ Finset.Ico (t + 1) ℓ, 1 / ((k : ℝ) - 1))

end SubmodGAPRandOrder


