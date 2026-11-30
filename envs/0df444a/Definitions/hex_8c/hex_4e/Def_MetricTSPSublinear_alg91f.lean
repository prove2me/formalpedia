-- Prove2me | Definitions.hex_8c.hex_4e.Def_MetricTSPSublinear_alg91f
-- name    : MetricTSPSublinear_alg91f
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:27:26.529583+00:00
-- url     : https://prove2.me/theorems/8c4ed8c5-8e5f-4392-80fc-ccd4642a2969
-- title:
--   Lemma 9.1 algorithm with representation-level τ̂ estimator
-- statement:
--   This definition file revises the $\widehat\tau$ estimator of the sublinear algorithm of Lemma 9.1 (the algorithm specified in `MetricTSPSublinear_alg91e`) so that it follows the representation-level implementation of §9.2.2 of the source. Everything not listed below is reused from `alg91e`.
--
--   1. **Discarded segments.** After peeling the conflict graph with uniformly random pivots, a segment $e$ outside the removed set $X$ is discarded when
--   $$\big|\mathrm{pot}(e)\setminus \widetilde X\big|>\mathrm{thr},\qquad \widetilde X=\bigcup_{u\in I}\mathrm{pot}(u),$$
--   where $I$ is the set of accepted pivots and $\mathrm{pot}(u)$ are the potential conflicts (representations) of $u$. Previously the count was taken against $X$ itself.
--
--   2. **Laws on potential conflicts.** The implementation must satisfy a representation law: an owner map sends each representation to the canonical code of its segment; every conflict of $u$ is witnessed by a representation in $\mathrm{pot}(u)$, and a potential conflict whose owner is non-isolated is a real conflict. This is what one fragment exploration computes (Claim 9.7); the two previous laws forced $\mathrm{pot}(u)=N(u)$ exactly.
--
--   3. **Peeling samples.** Each execution draws $T_p\cdot\lceil n^{a_0/10}\rceil$ peeling samples instead of $T_p$, because the hitting argument now counts representations.
--
--   4. **Greedy matching priorities.** The random greedy maximal matching uses the inverse of the rank-sorting permutation as edge priorities, so that it depends only on the ranks and not on an unspecified enumeration of the edges.
--
--   The RAM interface `RamInterface` has the same shape as before, with these definitions.
--
--   **Formalization Note** The file is a minimal diff: the namespace `MTSPS9F` restates only `TpE`, the randomness types, `peelXt`, `peelXp`, `peelH`, `rankPerm`, `rgmm`, `Zone`, `tauHat`, `Lhat`, `alg`, `algCut`, `PotRep`, `Impl.Lawful`, `Impl.Lawful2` and `RamInterface`.
-- source:
--   Azarmehr–Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, §9.2.2 (Claims 9.7, 9.8, 9.10, 9.11), §9.3

import Mathlib
import Definitions.hex_b7.hex_83.Def_MetricTSPSublinear_alg91e

/-!
# The algorithm of Lemma 9.1 with the representation-level `τ̂` phase (`F` variant)

Azarmehr, Behnezhad, *Metric TSP in Sublinear Time: Breaking Two Approximation*, arXiv:2611.04283, §9.2.2
(Claims 9.7, 9.8, 9.11).

This file is a **minimal diff** against `Definitions/Def_MetricTSPSublinear_alg91e.lean` (namespace `MTSPS9E`).
Everything not listed below is reused by reference (`MTSPS9E.Par`, `Par.std`, `ΩB`, `ΩC`, `Stage`, `outcome`,
`Impl`, `AhatAlg`, `delV`, `peelX`, `prob`, `amax`, …).  The definitions of the τ̂ estimator and of
the output `L̂` are restated here in namespace `MTSPS9F` because they mention the changed objects.

## The change

1. **The `X'` test uses the representation set `X̃`** (paper §9.2.2: the algorithm only ever sees
   *representations* of segments, and the set it removes is `X̃ = ⋃_{u ∈ I} pot(u)`, the potential conflicts of
   the accepted pivots `I` of the peeling process on `cg`).  The discarded set is now
     `X' = {e ∉ X : thr < |pot e \ X̃|}`            (`peelXp`, with `X̃ = peelXt`)
   instead of `{e ∉ X : thr < |pot e \ X|}` in `MTSPS9E.peelXp`.  `peelX`, `N(I)`, `H = cg − (X ∪ X')`, `Zone`,
   `tauHat`, `Lhat`, `alg`, `algCut` keep their `alg91e` definitions (they are re-instantiated here only because
   they mention `peelXp`, `rgmm` (change 4) or the randomness types).
2. **Laws on `pot`**: `MTSPS9E.Impl.Lawful.pot_sup` (`N_cg(u) ⊆ pot u`) and `MTSPS9E.Impl.Lawful2.pot_real`
   (`pot u ⊆ N_cg(u)`) are dropped; `Lawful2` instead requires the representation law `PotRep cg pot`: an
   *owner map* `own` (representation ↦ canonical code of its segment) such that every conflict of `u` is
   witnessed by a representation in `pot u`, and a potential conflict whose owner is non-isolated is a real
   conflict (what one fragment exploration computes, Claim 9.7).  The old pair of laws forced `pot = N_cg`, which
   a sublinear program cannot compute (it would need one exploration per point near the fragment).
3. **Number of peeling samples**: `ΩT` draws `TpE P n = P.Tp n · ⌈npow n (P.a0/10)⌉₊` peeling samples instead of
   `P.Tp n` (the hitting argument of Claim 9.8 counts representations instead of segments and loses the factor
   `N/U* ≈ n^{a0/10}/ε`).  `Par`, `Par.std` are unchanged; `ΩT`, `ΩE`, `Ω` are re-declared with `TpE`.
4. **Random greedy matching priorities**: `rankPerm H ρ` is the *inverse* of the (rank, index)-sorting
   permutation (`MTSPS9E.rankPerm` passed the sorted list of edges where `RandomGreedyMIS.GM` expects the
   priority of each edge, making `MTSPS9E.rgmm` depend on the unspecified edge enumeration); `rgmm` uses it.

The RAM interface `MTSPS9F.RamInterface ε a` has the same shape as `MTSPS9E.RamInterface ε a`, with the new
randomness type `Ω`, the new law `Impl.Lawful2` and the new output `algCut`.
-/

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9F
open MTSPS9E Finset SimpleGraph TreeCoverLB MetricTSPSublinear

/-! ## Randomness (change 3) -/

/-- Number of peeling attempts of one execution of the τ̂ estimator (§9.2.2): `Tp · ⌈n^{a0/10}⌉`
(`MTSPS9E.ΩT` used `Tp`; the hitting argument of Claim 9.8 on representations loses the factor `N/U*`). -/
noncomputable def TpE (P : Par) (n : ℕ) : ℕ := P.Tp n * ⌈npow n (P.a0 / 10)⌉₊

/-- One execution of the τ-estimator (as `MTSPS9E.ΩT`, with `TpE` peeling samples): peeling samples, ranks of
all potential edges, vertex samples (RGMM), samples for `|N(I)|`. -/
abbrev ΩT (P : Par) (n : ℕ) : Type :=
  Tup (P.mU n) (MTSPS9F.TpE P n) × (Sym2 (Fin (2 ^ P.mU n)) → Fin (2 ^ P.mR n)) × Tup (P.mU n) (P.sV n) ×
    Tup (P.mU n) (P.sN n)

/-- Estimation randomness: importance samples for `Â`, and `reps` executions of the τ-estimator
(as `MTSPS9E.ΩE`, with the new `ΩT`). -/
abbrev ΩE (P : Par) (n : ℕ) : Type := Tup (P.mA n) (P.sA n) × (Fin (P.reps n) → MTSPS9F.ΩT P n)

/-- All random choices (as `MTSPS9E.Ω`, with the new `ΩE`). -/
abbrev Ω (P : Par) (n : ℕ) : Type := ΩB P n × ΩC P n × MTSPS9F.ΩE P n

/-! ## The representation-level `X'` test (change 1) -/

section TauHat
variable {N : ℕ} (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ)

/-- The representation set `X̃ = ⋃_{u ∈ I} pot u` of §9.2.2: the potential conflicts of the accepted pivots `I`
of the (unchanged) peeling run `MTSPPEELE.run` on `G`. -/
noncomputable def peelXt {T : ℕ} (f : Fin T → Fin N) : Finset (Fin N) :=
  (MTSPPEELE.run G T f).I.biUnion pot

/-- **The new `X'`**: codes not removed by the peeling that have more than `thr` potential conflicts outside the
representation set `X̃` (was: outside the removed set `X`, `MTSPS9E.peelXp`). -/
noncomputable def peelXp {T : ℕ} (f : Fin T → Fin N) : Finset (Fin N) :=
  univ.filter (fun e => e ∉ peelX G f ∧ thr < (pot e \ MTSPS9F.peelXt G pot f).card)

/-- `H = G \ (X ∪ X')` (as `MTSPS9E.peelH`, with the new `X'`). -/
noncomputable def peelH {T : ℕ} (f : Fin T → Fin N) : SimpleGraph (Fin N) :=
  delV G (peelX G f ∪ MTSPS9F.peelXp G pot thr f)

/-- **Priorities of the edges of `H`** from the ranks `ρ` (ties broken by edge index): edge `i` gets the
position of `i` in the (rank, index)-sorted order.  `Tuple.sort` returns the sorted list of indices (position ↦
edge), so its *inverse* is the priority map (edge ↦ position) that `RandomGreedyMIS.GM` expects.
(Fixes `MTSPS9E.rankPerm`, which passes the sorted list itself, so that `MTSPS9E.rgmm` depends on the
unspecified enumeration `edgeEnum` of the edges.) -/
noncomputable def rankPerm (H : SimpleGraph (Fin N)) {mR : ℕ} (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) :
    Equiv.Perm (Fin H.edgeFinset.card) :=
  (Tuple.sort (fun i => toLex (ρ ((RandomGreedyMIS.edgeEnum H i : H.edgeFinset) : Sym2 (Fin N)), i))).symm

/-- Random greedy maximal matching of `H` in rank order (as `MTSPS9E.rgmm`, with the corrected `rankPerm`). -/
noncomputable def rgmm (H : SimpleGraph (Fin N)) {mR : ℕ} (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) :
    Finset (Sym2 (Fin N)) :=
  RandomGreedyMIS.GM H (MTSPS9F.rankPerm H ρ)

/-- One execution: `Z = |N(I)|^ + 2 µ̂_H`, with `µ̂_H` truncated to `[0, U*/2]` (verbatim `MTSPS9E.Zone`,
with the new `peelH` and the corrected `rgmm`). -/
noncomputable def Zone (Ustar : ℝ) {T mR sV sN : ℕ} (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR))
    (uV : Fin sV → Fin N) (uN : Fin sN → Fin N) : ℝ :=
  let H := MTSPS9F.peelH G pot thr f
  let M := MTSPS9F.rgmm H ρ
  let muHat := min (Ustar / 2)
    ((N : ℝ) / (2 * sV) * ((univ.filter (fun i => ∃ e ∈ M, uV i ∈ e)).card : ℝ))
  let nI := (N : ℝ) / sN * ((univ.filter (fun i => uN i ∈ (MTSPPEELE.run G T f).NI)).card : ℝ)
  nI + 2 * muHat

end TauHat

/-! ## The output (verbatim `alg91e`, re-instantiated) -/

section Output
variable (P : Par) {n : ℕ} (d : Fin n → Fin n → ℝ) (Mhat : ℝ) (im : Impl P d)

/-- **`τ̂`** (Claim 9.11): `σ/4 · max(0, Ẑ − εU*/4)`, `Ẑ` the mean of `reps` executions of the new `Zone`,
`U* = 2M̂/σ` (verbatim `MTSPS9E.tauHat`). -/
noncomputable def tauHat (St : Stage n) (ωc : ΩC P n) (ωt : Fin (P.reps n) → MTSPS9F.ΩT P n) : ℝ :=
  let Ustar := 2 * Mhat / St.σ
  let Zbar := (∑ i, MTSPS9F.Zone (im.cg St ωc) (im.pot St ωc) (P.thr n) Ustar (ωt i).1 (ωt i).2.1
    (ωt i).2.2.1 (ωt i).2.2.2) / P.reps n
  St.σ / 4 * max 0 (Zbar - P.ε * Ustar / 4)

/-- **`L̂ = max(0, Σ_reg K_P + Â − 2τ̂ − 3εM̂)`** (Algorithm 1, line 7; verbatim `MTSPS9E.Lhat`, with the new
`τ̂`; `Â = MTSPS9E.AhatAlg` is unchanged). -/
noncomputable def Lhat (St : Stage n) (ωc : ΩC P n) (ωe : MTSPS9F.ΩE P n) : ℝ :=
  max 0 (im.Lreg St ωc + AhatAlg P d Mhat im St ωc ωe.1 - 2 * MTSPS9F.tauHat P d Mhat im St ωc ωe.2 -
    3 * P.ε * Mhat)

/-- **The algorithm** as a function of the random choices (verbatim `MTSPS9E.alg`).  Small instances: exact `K`. -/
noncomputable def alg (ω : MTSPS9F.Ω P n) : ℝ :=
  if n < P.n0 then cutLP d univ else
    match outcome P d Mhat ω.1 with
    | .early v => v
    | .fail => 0
    | .run St => MTSPS9F.Lhat P d Mhat im St ω.2.1 ω.2.2

/-- With the global query budget: output `0` if the query count `cost ω` exceeds `budget`
(§9.3; verbatim `MTSPS9E.algCut`). -/
noncomputable def algCut (cost : MTSPS9F.Ω P n → ℕ) (budget : ℕ) (ω : MTSPS9F.Ω P n) : ℝ :=
  if cost ω ≤ budget then MTSPS9F.alg P d Mhat im ω else 0

end Output

/-! ## Laws (change 2) -/

/-- **The representation law** (§9.2.2, Claim 9.7) for a conflict graph `G` on codes and potential conflicts
`pot`: there is an owner map `own` (a representation ↦ the canonical code of its segment) such that
(R1) every conflict `G.Adj u v` is witnessed by a representation `r ∈ pot u` with `own r = v`, and
(R2) if `r ∈ pot u` and `own r` is non-isolated, then `own r` is a real conflict of `u`.
Replaces the pair `pot_sup`/`pot_real` (which forced `pot u = N_G(u)`). -/
def PotRep {N : ℕ} (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) : Prop :=
  ∃ own : Fin N → Fin N,
    (∀ u v, G.Adj u v → ∃ r ∈ pot u, own r = v) ∧
    (∀ u r w, r ∈ pot u → G.Adj (own r) w → G.Adj u (own r))

namespace Impl
variable {P : Par} {n : ℕ} {d : Fin n → Fin n → ℝ} (im : MTSPS9E.Impl P d)

/-- **Laws** (for every stage produced by `outcome`): `MTSPS9E.Impl.Lawful` without `pot_sup`; all other
fields verbatim. -/
structure Lawful (Mhat : ℝ) : Prop where
  core_law : ∀ ωb St, outcome P d Mhat ωb = .run St → ACoreLaw d St (im.core St)
  cells_law : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc, ACellsLaw (im.cells St ωc)
  cells_pd : ∀ ωb St, outcome P d Mhat ωb = .run St →
    PortDensityA d St.S (im.core St) (im.cells St) St.ℓ (6 * St.S.card / 2 ^ P.g n)
      (8 * St.ℓ * St.S.card) (4 * St.S.card)
  /-- `K_P` bounds every feasible local solution of a regular cell … -/
  KP_bound : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc (Q : (im.cells St ωc).Idx),
    ¬ (im.cells St ωc).Contracted d St Q →
    ∀ (k : ℕ) (t : WeightedTree (Fin k)) ev ep, (im.cells St ωc).Feasible d Q t ev ep →
      ∑ e ∈ t.G.edgeFinset, t.w e ≤ im.KP St ωc Q
  /-- … and is attained (the maximum). -/
  KP_attained : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc (Q : (im.cells St ωc).Idx),
    ¬ (im.cells St ωc).Contracted d St Q →
    ∃ (k : ℕ) (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin (im.core St).m → Fin k),
      (im.cells St ωc).Feasible d Q t ev ep ∧ ∑ e ∈ t.G.edgeFinset, t.w e = im.KP St ωc Q
  /-- optimal admissible fragment shortenings (10), algorithm orientation -/
  short_adm : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc j,
    MTSP811E.AdmissibleR St.tree d ((im.cells St ωc).FF d St j) ((im.cells St ωc).Fo d St j) St.lam St.r
      (im.short St ωc j)
  short_opt : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc j t',
    MTSP811E.AdmissibleR St.tree d ((im.cells St ωc).FF d St j) ((im.cells St ωc).Fo d St j) St.lam St.r t' →
      ∑ x ∈ univ.erase St.tree.root, t' x ≤ ∑ x ∈ univ.erase St.tree.root, im.short St ωc j x
  /-- the encoded conflict graph: `τ = (σ/2) µ(cg)` (`GraphMatching.fracVC_eq`) -/
  cg_tau : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc,
    St.σ / 2 * (GraphMatching.matchingNumber (im.cg St ωc) : ℝ) = im.tau St ωc

/-- **Laws, strengthened** (`Lawful` plus the conflict-graph laws used by the `τ̂` analysis, §9.2.2): the encoded
conflict graph is bipartite (a double cover), has at most `U* = 2M̂/σ` non-isolated vertices, and the potential
conflicts satisfy the representation law `PotRep` (replacing `MTSPS9E.Impl.Lawful2.pot_real`). -/
structure Lawful2 (Mhat : ℝ) : Prop extends MTSPS9F.Impl.Lawful im Mhat where
  cg_bip : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc,
    ∃ side : Fin (2 ^ P.mU n) → Bool, ∀ u v, (im.cg St ωc).Adj u v → side u ≠ side v
  cg_size : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc,
    ((univ.filter (fun u => ∃ v, (im.cg St ωc).Adj u v)).card : ℝ) ≤ 2 * Mhat / St.σ
  pot_rep : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc,
    MTSPS9F.PotRep (im.cg St ωc) (im.pot St ωc)

end Impl

/-! ## The RAM interface -/

/-- **The RAM interface of Lemma 9.1** for the representation-level algorithm (same shape as
`MTSPS9E.RamInterface`, with the new randomness `MTSPS9F.Ω`, the laws `MTSPS9F.Impl.Lawful2` and the output
`MTSPS9F.algCut`): for the standard parameters there are an admissible program, a coin budget `B`, a
measure-preserving decoding of tapes into random choices, a query-cost function with tail `≤ 1/12`, and a family
of lawful implementations, such that the program's output on every tape is the cut-off algorithm's value on the
decoded choices, with at most `C (n+2)^{2−a/10} log(n+2)^k` queries. -/
def RamInterface (ε a : ℝ) : Prop :=
    ∃ (Prog : SublinearSteiner.Program) (C : ℝ) (k : ℕ) (B : ℕ → ℕ)
      (dec : ∀ n, (Fin (B n) → Bool) → MTSPS9F.Ω (Par.std ε a) n)
      (im : ∀ {n : ℕ} (d : Fin n → Fin n → ℝ), MTSPS9E.Impl (Par.std ε a) d)
      (cost : ∀ {n : ℕ} (_ : Fin n → Fin n → ℝ) (_ : ℝ), MTSPS9F.Ω (Par.std ε a) n → ℕ) (budget : ℕ → ℕ),
      SublinearSteiner.Admissible Prog ∧
      (∀ n (E : MTSPS9F.Ω (Par.std ε a) n → Prop),
        ((Finset.univ.filter (fun tape : Fin (B n) → Bool => E (dec n tape))).card : ℝ) =
          prob E * 2 ^ (B n)) ∧
      ∀ (n : ℕ) (d : Fin n → Fin n → ℝ), DoublingMST.IsMetric d → ∀ Mhat : ℝ,
        DoublingMST.mstWeight d ≤ Mhat → Mhat ≤ 2 * DoublingMST.mstWeight d →
        MTSPS9F.Impl.Lawful2 (im d) Mhat ∧
        prob (fun ω => budget n < cost d Mhat ω) ≤ 1 / 12 ∧
        ∀ tape : Fin (B n) → Bool,
          (runWithEstimate Prog d Mhat tape (B n)).output =
            some (MTSPS9F.algCut (Par.std ε a) d Mhat (im d) (cost d Mhat) (budget n) (dec n tape)) ∧
          ((runWithEstimate Prog d Mhat tape (B n)).queries : ℝ) ≤
            C * ((n : ℝ) + 2) ^ (2 - a / 10) * Real.log ((n : ℝ) + 2) ^ k

end MTSPS9F


