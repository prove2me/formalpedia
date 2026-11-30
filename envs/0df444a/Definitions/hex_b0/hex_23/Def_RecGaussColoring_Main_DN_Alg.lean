-- Prove2me | Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg
-- name    : RecGaussColoring_Main_DN_Alg
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:52:28.382764+00:00
-- url     : https://prove2.me/theorems/b0236079-5bdf-58f4-b99a-053bc1eb6e33
-- title:
--   The KTY24 dense-progress algorithm with integer thresholds
-- statement:
--   This file defines a concrete deterministic algorithm $\mathrm{alg}_P : \mathrm{Graph3}\to\mathrm{List}\ \mathbb Z$ that seeks *progress* towards an $\tilde O(k)$-colouring of a 3-colourable graph of large minimum degree, following Blum (J. ACM 1994) and Kawarabayashi–Thorup–Yoneda (arXiv 2406.00357, 2024, Algorithms 1–4), with all thresholds made integral.
--
--   **Parameters.** $P=(Q,a_{\mathrm{out}},a_\Psi,l,m,R)$ gives the progress target $kk=\lfloor n^{a_{\mathrm{out}}/Q}\rfloor$, Blum's parameter $\Psi=\lfloor n^{a_\Psi/Q}\rfloor$ (the role of $n/k^2$), the Approx-IS depth $l$, degree bins of ratio $1+1/m$, and at most $R$ outer rounds.
--
--   **Subroutines.**
--   1. *Graph API*: $N_Y(v)$, $N_Y(X)$, $d_Y(v)$, $|E(S,T)|=\sum_{t\in T}d_S(t)$, characteristic vectors.
--   2. *Bipartiteness*: parity-of-BFS-distance colouring, component by component; `twoColorSide W` returns a side $A$ when the colouring is proper on $G[W]$.
--   3. *Multichromatic test* (Blum, Cor. 4; KTY24, Lemma 5): an edge in $X$, or a non-bipartite $G[N(X)]$, certifies that $X$ is multichromatic in every 3-colouring; a small neighbourhood $|N(X)|\le kk|X|$ is type-2 progress; the larger side of a bipartite $G[N(X)]$ is type-1 progress when $n\le kk\cdot|\text{side}|$.
--   4. *Common-neighbour phase* (Blum, Thm. 3): a pair $u<v$ with $\ge\Psi$ common neighbours forming a multichromatic set gives same-colour progress $[3,u,v]$.
--   5. *cut-or-color* (KTY24, Algorithm 2) with X-extensions and the strengthened Y-extensions through $N(r_0)$.
--   6. *Inner loop* (KTY24, Algorithm 1): high-degree set $U=\{v\in T: d_S(v)\ge\delta/4\}$, multichromatic test on $U$, cut-or-color for each $t\in U$ in increasing order, recursion on the first sparse cut until $|E(X,Y)|<\delta|Y|/2$; if every call reports "monochromatic" and $S\subseteq N(r_0)$, output the two smallest vertices of $S$.
--   7. *Side cuts and best cut* (KTY24, Algorithm 4), *regularize* (KTY24, Algorithm 3: buckets $[(4/3)^\ell,(4/3)^{\ell+1})$, $\delta_r=(4/3)^\ell/4$, $\Delta_r=\mathrm{avg}\,d_{U_\ell}(S)/4$, simultaneous peeling to the core).
--   8. *Approx-IS* (Blum, Lemma 11 and Appendix A): BFS from the smallest remaining vertex; an edge inside a layer $i\le l$ closes an odd cycle of length $\le 2l+1$ along the two BFS parent paths, which is deleted; otherwise $S_{i_0}=V_{i_0}\cup V_{i_0-2}\cup\cdots$ with minimal $|N(S_i)|/|S_i|$ joins the independent set.
--   9. *Two-level candidates* (Blum, Thms. 7–8): for each $(v,i,j)$, $S=N(v)\cap I_j$ and $T=N_i(S)$ with degree bins of ratio $1+1/m$.
--
--   **The algorithm.** Run the common-neighbour phase; otherwise, for the first triple $(v,i,j)$ whose run succeeds, output its result: type-1 progress from Approx-IS on $G[T]$, or the outcome of at most $R$ outer rounds started from $\mathrm{regularize}(S,T)$ with root $v$. The output $[0]$ signals failure.
--
--   **Analysis predicates.** `GlobalOK P I`: $\Psi\ge1$, $2n\le kk^2\Psi$ (the multichromatic test is conclusive on sets of size $\ge\Psi$), and every two distinct vertices have fewer than $\Psi$ common neighbours. `RoundCore I r0 S T δ Δ`: $S\subseteq N(r_0)$, $S,T\neq\emptyset$, $\delta>0$, $d_T(s)\ge\Delta$ for $s\in S$ and $\delta<d_S(t)\le 6\delta$ for $t\in T$ (KTY24's regular two-level structure with the corrected constant $6$ in place of $5$).
--
--   **Formalization Note.** All definitions are classical (`open scoped Classical`) but choice-free: every selection is "the smallest index" or an explicit fold, so the algorithm is a well-defined function that a RAM program can implement exactly.
-- source:
--   Kawarabayashi–Thorup–Yoneda, Better coloring of 3-colorable graphs, arXiv 2406.00357 (2024), Algorithms 1–4, §§2–5; Blum, New approximation algorithms for graph coloring, J. ACM 41 (1994), Cor. 4, Thm. 3, Thms. 7–8, Lemma 11 and Appendix A

import Definitions.hex_5f.hex_b8.Def_RecGaussColoring_Main_Progress

/-!
# The dense-progress algorithm (Kawarabayashi–Thorup–Yoneda 2024, fixed-gap form)

A concrete deterministic algorithm `alg P I : List ℤ` on `Graph3` inputs: Blum's common-neighbour
test, Blum's two-level neighbourhood structure (degree bins + Approx-IS), and the KTY24 recursion
(inner loop with cut-or-color, side cuts, regularization).  All sets are `Finset (Fin I.n)`; all
thresholds are integers or rationals computed from integer parameters `P : Prm`.
Every output is either a certified progress list (tags 1, 2, 3) or the failure list `[0]`.
-/

noncomputable section
open scoped Classical

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

/-! ## Graph API -/

section api
variable (I : Graph3)

/-- `N_Y(v)`: neighbours of `v` inside `Y`. -/
def nbIn (Y : Finset (Fin I.n)) (v : Fin I.n) : Finset (Fin I.n) := Y.filter fun y => I.G.Adj v y

/-- `N(v)`: all neighbours of `v`. -/
def nb (v : Fin I.n) : Finset (Fin I.n) := nbIn I Finset.univ v

/-- `N_Y(X)`: vertices of `Y` adjacent to some vertex of `X`. -/
def nbSetIn (Y X : Finset (Fin I.n)) : Finset (Fin I.n) := Y.filter fun y => ∃ x ∈ X, I.G.Adj x y

/-- `d_Y(v) = |N_Y(v)|`. -/
def deg (Y : Finset (Fin I.n)) (v : Fin I.n) : ℕ := (nbIn I Y v).card

/-- `|E(S,T)|` counted as `∑_{t ∈ T} d_S(t)` (ordered adjacent pairs `(t,s)`, `t ∈ T`, `s ∈ S`). -/
def edgeCount (S T : Finset (Fin I.n)) : ℕ := ∑ t ∈ T, deg I S t

/-- Characteristic vector of a vertex set (the payload format of progress outputs). -/
def encSet (X : Finset (Fin I.n)) : List ℤ :=
  (List.finRange I.n).map fun i => if i ∈ X then 1 else 0

/-- The smallest vertex satisfying `p`, if any. -/
def firstIn (p : Fin I.n → Prop) : Option (Fin I.n) :=
  (List.finRange I.n).find? fun x => decide (p x)

end api

/-! ## Parameters -/

/-- Integer parameters of the algorithm. Thresholds: `kk = ⌊n^{aOut/Q}⌋` (progress target),
`Ψ = ⌊n^{aPsi/Q}⌋`, Approx-IS depth `lIS`, Blum degree bins of ratio `1 + 1/binM`,
and at most `rounds` outer rounds. -/
structure Prm where
  Q : ℕ
  aOut : ℕ
  aPsi : ℕ
  lIS : ℕ
  binM : ℕ
  rounds : ℕ

/-- Integer `Q`-th root: the largest `r ≤ x` with `r ^ Q ≤ x`. -/
def iroot (x Q : ℕ) : ℕ := Nat.findGreatest (fun r => r ^ Q ≤ x) x

/-- Progress target `kk = ⌊n^{aOut/Q}⌋`. -/
def Prm.kk (P : Prm) (n : ℕ) : ℕ := iroot (n ^ P.aOut) P.Q

/-- Blum's parameter `Ψ = ⌊n^{aPsi/Q}⌋` (playing the role of `n/k²`). -/
def Prm.psi (P : Prm) (n : ℕ) : ℕ := iroot (n ^ P.aPsi) P.Q

/-! ## Bipartiteness by BFS -/

section bfs
variable (I : Graph3)

/-- One BFS step inside `W`: `(layer, visited) ↦ (new layer, visited ∪ new layer)`. -/
def bfsStep (W : Finset (Fin I.n)) (p : Finset (Fin I.n) × Finset (Fin I.n)) :
    Finset (Fin I.n) × Finset (Fin I.n) :=
  (nbSetIn I W p.1 \ p.2, p.2 ∪ (nbSetIn I W p.1 \ p.2))

/-- BFS from `v` inside `W` after `i` steps. -/
def bfs (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) : Finset (Fin I.n) × Finset (Fin I.n) :=
  (bfsStep I W)^[i] ({v}, {v})

/-- The `i`-th BFS layer (vertices at distance exactly `i` from `v` in `G[W]`, for `v ∈ W`). -/
def layer (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) : Finset (Fin I.n) := (bfs I W v i).1

/-- The BFS ball of radius `i` around `v` in `G[W]`. -/
def ball (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) : Finset (Fin I.n) := (bfs I W v i).2

/-- Union of the even BFS layers from `v` in `G[W]`. -/
def evenLayers (W : Finset (Fin I.n)) (v : Fin I.n) : Finset (Fin I.n) :=
  ((Finset.range (I.n + 1)).filter fun i => i % 2 = 0).biUnion (layer I W v)

/-- Component-by-component parity colouring: repeatedly take the smallest remaining vertex,
put its even BFS layers into the accumulated side, and delete its component. -/
def twoColorAux : ℕ → Finset (Fin I.n) → Finset (Fin I.n) → Finset (Fin I.n)
  | 0, _, A => A
  | f + 1, R, A =>
    if h : R.Nonempty then
      twoColorAux f (R \ ball I R (R.min' h) I.n) (A ∪ evenLayers I R (R.min' h))
    else A

/-- The candidate side of a 2-colouring of `G[W]`. -/
def twoColorSet (W : Finset (Fin I.n)) : Finset (Fin I.n) := twoColorAux I (W.card + 1) W ∅ ∩ W

/-- `some A` if the parity colouring is a proper 2-colouring of `G[W]` (sides `A`, `W \ A`),
otherwise `none`. -/
def twoColorSide (W : Finset (Fin I.n)) : Option (Finset (Fin I.n)) :=
  if Independent I (twoColorSet I W) ∧ Independent I (W \ twoColorSet I W) then
    some (twoColorSet I W) else none

end bfs

/-! ## Blum's multichromatic test -/

/-- Result of the multichromatic test. -/
inductive MCRes where
  | prog (out : List ℤ)
  | multi
  | unknown

section mc
variable (I : Graph3)

/-- Blum's multichromatic test on `X` (Blum 1994, Corollary 4; KTY24 Lemma 5):
an edge inside `X` certifies multichromatic; a small neighbourhood is P2 progress; a bipartite
`G[N(X)]` gives its larger side as P1 progress if it is large enough; a non-bipartite `G[N(X)]`
certifies multichromatic.  `unknown` only if the P1 candidate is too small. -/
def mcTest (P : Prm) (X : Finset (Fin I.n)) : MCRes :=
  if ¬ Independent I X then MCRes.multi
  else if X.Nonempty ∧ (neighbors I X).card ≤ P.kk I.n * X.card then
    MCRes.prog (2 :: encSet I X)
  else
    match twoColorSide I (neighbors I X) with
    | none => MCRes.multi
    | some A =>
      if I.n ≤ P.kk I.n * (if (neighbors I X \ A).card ≤ A.card then A else neighbors I X \ A).card
      then MCRes.prog (1 :: encSet I (if (neighbors I X \ A).card ≤ A.card then A
        else neighbors I X \ A))
      else MCRes.unknown

/-- Blum's common-neighbour phase (Blum 1994, Theorem 3): for the first pair `u < v` with at
least `Ψ` common neighbours, run the multichromatic test on `N(u) ∩ N(v)`; a multichromatic
common neighbourhood forces `u` and `v` to share a colour. -/
def commonPhase (P : Prm) : Option (List ℤ) :=
  (List.finRange I.n).findSome? fun u => (List.finRange I.n).findSome? fun v =>
    if u < v ∧ P.psi I.n ≤ (nb I u ∩ nb I v).card then
      match mcTest I P (nb I u ∩ nb I v) with
      | MCRes.prog out => some out
      | MCRes.multi => some [3, (u.val : ℤ), (v.val : ℤ)]
      | MCRes.unknown => none
    else none

end mc

/-! ## Cut-or-color (KTY24 Algorithm 2) -/

/-- Result of cut-or-color. -/
inductive CCRes (I : Graph3) where
  | prog (out : List ℤ)
  | mono
  | cut (X Y : Finset (Fin I.n))
  | fail

/-- One step of cut-or-color. -/
inductive CCStep (I : Graph3) where
  | done (r : CCRes I)
  | cont (X Y : Finset (Fin I.n))

section coc
variable (I : Graph3)

/-- One step of KTY24 Algorithm 2 on the state `(X, Y)`: stop with "monochromatic" if `X = S`;
otherwise perform the first X-extension (smallest `s ∈ S \ X` with `|N_Y(s)| ≥ Ψ`), else the
first Y-extension (smallest `t' ∈ T \ Y` with `|N_Y(N_{N(r0)}(t'))| ≥ Ψ`), each after a
multichromatic test; otherwise report the sparse cut `(X, Y)`. -/
def cocStep (P : Prm) (r0 : Fin I.n) (S T X Y : Finset (Fin I.n)) : CCStep I :=
  if S ⊆ X then CCStep.done CCRes.mono
  else
    match firstIn I (fun s => s ∈ S ∧ s ∉ X ∧ P.psi I.n ≤ deg I Y s) with
    | some s =>
      match mcTest I P (nbIn I Y s) with
      | MCRes.prog out => CCStep.done (CCRes.prog out)
      | MCRes.multi => CCStep.cont (insert s X) (Y ∪ nbIn I T s)
      | MCRes.unknown => CCStep.done CCRes.fail
    | none =>
      match firstIn I (fun t => t ∈ T ∧ t ∉ Y ∧
          P.psi I.n ≤ (nbSetIn I Y (nbIn I (nb I r0) t)).card) with
      | some t =>
        match mcTest I P (nbSetIn I Y (nbIn I (nb I r0) t)) with
        | MCRes.prog out => CCStep.done (CCRes.prog out)
        | MCRes.multi => CCStep.cont X (insert t Y)
        | MCRes.unknown => CCStep.done CCRes.fail
      | none => CCStep.done (CCRes.cut X Y)

/-- Iterate `cocStep` with fuel. -/
def cocLoop (P : Prm) (r0 : Fin I.n) (S T : Finset (Fin I.n)) :
    ℕ → Finset (Fin I.n) → Finset (Fin I.n) → CCRes I
  | 0, _, _ => CCRes.fail
  | f + 1, X, Y =>
    match cocStep I P r0 S T X Y with
    | CCStep.done r => r
    | CCStep.cont X' Y' => cocLoop P r0 S T f X' Y'

/-- cut-or-color`(S, T, t)`, started from `X = N_S(t)`, `Y = N_T(X)`. -/
def cutOrColor (P : Prm) (r0 : Fin I.n) (S T : Finset (Fin I.n)) (t : Fin I.n) : CCRes I :=
  cocLoop I P r0 S T (2 * I.n + 2) (nbIn I S t) (nbSetIn I T (nbIn I S t))

end coc

/-! ## Inner loop (KTY24 Algorithm 1, inner `repeat`) -/

/-- Result of the inner loop. -/
inductive InRes (I : Graph3) where
  | prog (out : List ℤ)
  | cut (X Y : Finset (Fin I.n))
  | fail

/-- One inner-loop step. -/
inductive InStep (I : Graph3) where
  | done (r : InRes I)
  | cont (X Y : Finset (Fin I.n))

section inner
variable (I : Graph3)

/-- Run cut-or-color for `t` in the given order; return the first result that is not
"monochromatic", or `none` if every call returned "monochromatic". -/
def scanU (P : Prm) (r0 : Fin I.n) (S T : Finset (Fin I.n)) : List (Fin I.n) → Option (CCRes I)
  | [] => none
  | t :: ts =>
    match cutOrColor I P r0 S T t with
    | CCRes.mono => scanU P r0 S T ts
    | r => some r

/-- Same-colour output `[3, u, v]` for the two smallest vertices of `S` (or `[0]`). -/
def monoPair (S : Finset (Fin I.n)) : List ℤ :=
  match (List.finRange I.n).filter (fun x => decide (x ∈ S)) with
  | u :: v :: _ => [3, (u.val : ℤ), (v.val : ℤ)]
  | _ => [0]

/-- High `S`-degree vertices of `T`: `U = {v ∈ T : d_S(v) ≥ δ/4}`. -/
def highDeg (δ : ℚ) (S T : Finset (Fin I.n)) : Finset (Fin I.n) :=
  T.filter fun v => δ / 4 ≤ (deg I S v : ℚ)

/-- One iteration of the inner loop of round `j` (threshold `δ = δ_j`) on the subproblem `(S, T)`. -/
def innerStep (P : Prm) (r0 : Fin I.n) (δ : ℚ) (S T : Finset (Fin I.n)) : InStep I :=
  if S.card ≤ 1 then InStep.done InRes.fail
  else if (highDeg I δ S T).card < P.psi I.n then InStep.done InRes.fail
  else
    match mcTest I P (highDeg I δ S T) with
    | MCRes.prog out => InStep.done (InRes.prog out)
    | MCRes.unknown => InStep.done InRes.fail
    | MCRes.multi =>
      match scanU I P r0 S T ((List.finRange I.n).filter fun x => decide (x ∈ highDeg I δ S T)) with
      | none => if S ⊆ nb I r0 then InStep.done (InRes.prog (monoPair I S))
                else InStep.done InRes.fail
      | some (CCRes.prog out) => InStep.done (InRes.prog out)
      | some (CCRes.cut X Y) =>
        if (edgeCount I X Y : ℚ) < δ * Y.card / 2 then InStep.done (InRes.cut X Y)
        else InStep.cont X Y
      | some _ => InStep.done InRes.fail

/-- The inner loop with fuel. -/
def innerLoop (P : Prm) (r0 : Fin I.n) (δ : ℚ) :
    ℕ → Finset (Fin I.n) → Finset (Fin I.n) → InRes I
  | 0, _, _ => InRes.fail
  | f + 1, S, T =>
    match innerStep I P r0 δ S T with
    | InStep.done r => r
    | InStep.cont X Y => innerLoop P r0 δ f X Y

end inner

/-! ## Side cuts and regularization -/

section reg
variable (I : Graph3)

/-- The side cut of `u` (KTY24 §4): `X'(u) = N_{S_j}(u) \ X`, `Y'(u) = N_{T_j}(X'(u)) \ Y`. -/
def sideCut (Sj Tj X Y : Finset (Fin I.n)) (u : Fin I.n) : Finset (Fin I.n) × Finset (Fin I.n) :=
  (nbIn I Sj u \ X, nbSetIn I Tj (nbIn I Sj u \ X) \ Y)

/-- KTY24 Algorithm 4 combined with the choice in Algorithm 1: the cut with the smallest `Y`
among the final sparse cut `(X, Y)` and the side cuts of the `u ∈ Y` with
`d_{S_j \ X}(u) ≥ δ/3` (ties: the sparse cut, then the smallest `u`). -/
def roundCut (δ : ℚ) (Sj Tj X Y : Finset (Fin I.n)) : Finset (Fin I.n) × Finset (Fin I.n) :=
  ((List.finRange I.n).filter fun u => decide (u ∈ Y ∧ δ / 3 ≤ ((nbIn I Sj u \ X).card : ℚ))).foldl
    (fun best u => if (sideCut I Sj Tj X Y u).2.card < best.2.card then sideCut I Sj Tj X Y u
      else best) (X, Y)

/-- Lower end `(4/3)^ℓ` of the `ℓ`-th regularization bucket. -/
def bucketLo (ℓ : ℕ) : ℚ := (4 / 3 : ℚ) ^ ℓ

/-- `U_ℓ = {v ∈ T : d_S(v) ∈ [(4/3)^ℓ, (4/3)^{ℓ+1})}`. -/
def bucket (S T : Finset (Fin I.n)) (ℓ : ℕ) : Finset (Fin I.n) :=
  T.filter fun v => bucketLo ℓ ≤ (deg I S v : ℚ) ∧ (deg I S v : ℚ) < bucketLo (ℓ + 1)

/-- `avg d_S(T)` (zero if `T = ∅`). -/
def avgDeg (S T : Finset (Fin I.n)) : ℚ := (edgeCount I S T : ℚ) / T.card

/-- The chosen bucket: among `ℓ < 4n + 4` with `(4/3)^ℓ ≥ avg d_S(T) / 2`, the one maximizing
`|E(U_ℓ, S)|` (ties: smallest `ℓ`). -/
def regBucket (S T : Finset (Fin I.n)) : ℕ :=
  ((List.range (4 * I.n + 4)).filter fun ℓ => decide (avgDeg I S T / 2 ≤ bucketLo ℓ)).foldl
    (fun b ℓ => if edgeCount I S (bucket I S T b) < edgeCount I S (bucket I S T ℓ) then ℓ else b)
    (((List.range (4 * I.n + 4)).filter fun ℓ => decide (avgDeg I S T / 2 ≤ bucketLo ℓ)).headD 0)

/-- One simultaneous peeling step: keep `s ∈ S` with `d_T(s) > Δr` and `w ∈ T` with
`d_S(w) > δr`. -/
def peelStep (Δr δr : ℚ) (p : Finset (Fin I.n) × Finset (Fin I.n)) :
    Finset (Fin I.n) × Finset (Fin I.n) :=
  (p.1.filter fun s => Δr < (deg I p.2 s : ℚ), p.2.filter fun w => δr < (deg I p.1 w : ℚ))

/-- `regularize(S, T)` (KTY24 Algorithm 3): returns `(S_r, T_r, δ_r)` with `δ_r = (4/3)^ℓ / 4`,
`Δ_r = avg d_{U_ℓ}(S) / 4`, after peeling to the core. -/
def regularize (S T : Finset (Fin I.n)) : Finset (Fin I.n) × Finset (Fin I.n) × ℚ :=
  ( ((peelStep I ((edgeCount I (bucket I S T (regBucket I S T)) S : ℚ) / (4 * S.card))
        (bucketLo (regBucket I S T) / 4))^[2 * I.n + 2] (S, bucket I S T (regBucket I S T))).1,
    ((peelStep I ((edgeCount I (bucket I S T (regBucket I S T)) S : ℚ) / (4 * S.card))
        (bucketLo (regBucket I S T) / 4))^[2 * I.n + 2] (S, bucket I S T (regBucket I S T))).2,
    bucketLo (regBucket I S T) / 4 )

end reg

/-! ## Outer loop -/

/-- Result of one outer round. -/
inductive RStep (I : Graph3) where
  | prog (out : List ℤ)
  | next (S T : Finset (Fin I.n)) (δ : ℚ)
  | fail

section outer
variable (I : Graph3)

/-- One outer round `j` on `(S_j, T_j, δ_j)`: inner loop, best cut, regularize. -/
def roundStep (P : Prm) (r0 : Fin I.n) (S T : Finset (Fin I.n)) (δ : ℚ) : RStep I :=
  match innerLoop I P r0 δ (I.n + 1) S T with
  | InRes.prog out => RStep.prog out
  | InRes.fail => RStep.fail
  | InRes.cut X Y =>
    RStep.next (regularize I (roundCut I δ S T X Y).1 (roundCut I δ S T X Y).2).1
      (regularize I (roundCut I δ S T X Y).1 (roundCut I δ S T X Y).2).2.1
      (regularize I (roundCut I δ S T X Y).1 (roundCut I δ S T X Y).2).2.2

/-- At most `R` outer rounds. -/
def rounds (P : Prm) (r0 : Fin I.n) : ℕ → Finset (Fin I.n) → Finset (Fin I.n) → ℚ → Option (List ℤ)
  | 0, _, _, _ => none
  | R + 1, S, T, δ =>
    match roundStep I P r0 S T δ with
    | RStep.prog out => some out
    | RStep.fail => none
    | RStep.next S' T' δ' => rounds P r0 R S' T' δ'

end outer

/-! ## Approx-IS (Blum 1994, Lemma 11 and Appendix A) -/

section approx
variable (I : Graph3)

/-- BFS parent of `x` in layer `i` (smallest neighbour in layer `i`; `x` itself if none). -/
def parentOf (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) (x : Fin I.n) : Fin I.n :=
  (firstIn I (fun y => y ∈ layer I W v i ∧ I.G.Adj x y)).getD x

/-- `anc W v i x k`: the ancestor `k` levels up of a vertex `x` of layer `i`. -/
def anc (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) (x : Fin I.n) : ℕ → Fin I.n
  | 0 => x
  | k + 1 => parentOf I W v (i - (k + 1)) (anc W v i x k)

/-- The first edge inside a BFS layer `i ≤ l` (smallest `i`, then `a`, then `b`). -/
def intraEdge (W : Finset (Fin I.n)) (v : Fin I.n) (l : ℕ) : Option (ℕ × Fin I.n × Fin I.n) :=
  (List.range (l + 1)).findSome? fun i => (List.finRange I.n).findSome? fun a =>
    (List.finRange I.n).findSome? fun b =>
      if a ∈ layer I W v i ∧ b ∈ layer I W v i ∧ I.G.Adj a b then some (i, a, b) else none

/-- The odd cycle closed by the intra-layer edge `ab` (layer `i`) and the two BFS parent paths
up to their last common vertex (of level `h`); it has `2(i - h) + 1` vertices. -/
def oddCycle (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) (a b : Fin I.n) : Finset (Fin I.n) :=
  (Finset.range (i - Nat.findGreatest (fun h => anc I W v i a (i - h) = anc I W v i b (i - h)) i + 1)).image
      (anc I W v i a) ∪
    (Finset.range (i - Nat.findGreatest (fun h => anc I W v i a (i - h) = anc I W v i b (i - h)) i + 1)).image
      (anc I W v i b)

/-- `S_i = V_i ∪ V_{i-2} ∪ …` for the BFS from `v` in `G[W]`. -/
def altLayers (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) : Finset (Fin I.n) :=
  ((Finset.range (i + 1)).filter fun j => j % 2 = i % 2).biUnion (layer I W v)

/-- The index `i0 ≤ l` minimizing `|N_W(S_i)| / |S_i|` (ties: smallest). -/
def bestLayer (W : Finset (Fin I.n)) (v : Fin I.n) (l : ℕ) : ℕ :=
  (List.range (l + 1)).foldl (fun b i =>
    if (nbSetIn I W (altLayers I W v i)).card * (altLayers I W v b).card <
        (nbSetIn I W (altLayers I W v b)).card * (altLayers I W v i).card then i else b) 0

/-- One step of Approx-IS on the state `(V, A, D)` (remaining vertices, independent set found,
deleted odd-cycle vertices): BFS from the smallest remaining vertex; delete the odd cycle of an
intra-layer edge if one exists; otherwise move `S_{i0}` into `A` and delete `S_{i0} ∪ N(S_{i0})`. -/
def isStep (l : ℕ) (p : Finset (Fin I.n) × Finset (Fin I.n) × Finset (Fin I.n)) :
    Finset (Fin I.n) × Finset (Fin I.n) × Finset (Fin I.n) :=
  if h : p.1.Nonempty then
    match intraEdge I p.1 (p.1.min' h) l with
    | some e => (p.1 \ oddCycle I p.1 (p.1.min' h) e.1 e.2.1 e.2.2, p.2.1,
        p.2.2 ∪ oddCycle I p.1 (p.1.min' h) e.1 e.2.1 e.2.2)
    | none =>
      (p.1 \ (altLayers I p.1 (p.1.min' h) (bestLayer I p.1 (p.1.min' h) l) ∪
          nbSetIn I p.1 (altLayers I p.1 (p.1.min' h) (bestLayer I p.1 (p.1.min' h) l))),
        p.2.1 ∪ altLayers I p.1 (p.1.min' h) (bestLayer I p.1 (p.1.min' h) l), p.2.2)
  else p

/-- Approx-IS with depth `l` on `G[T]`: the independent set accumulated after `|T| + 1` steps. -/
def approxIS (l : ℕ) (T : Finset (Fin I.n)) : Finset (Fin I.n) :=
  ((isStep I l)^[T.card + 1] (T, ∅, ∅)).2.1

end approx

/-! ## Two-level structure candidates and the full algorithm -/

section top
variable (I : Graph3)

/-- Lower end `(1 + 1/m)^i` of the `i`-th Blum degree bin. -/
def binLo (m i : ℕ) : ℚ := (1 + 1 / (m : ℚ)) ^ i

/-- `d` lies in bin `i`: `(1 + 1/m)^i ≤ d < (1 + 1/m)^{i+1}`. -/
def inBin (m i d : ℕ) : Prop := binLo m i ≤ (d : ℚ) ∧ (d : ℚ) < binLo m (i + 1)

/-- Number of bins scanned. -/
def numBins (P : Prm) (n : ℕ) : ℕ := P.binM * (n + 1) + 1

/-- Blum's candidate sets for `(v, i, j)`: `S = N(v) ∩ I_j` (global degree in bin `j`) and
`T = N_i(S)` (degree into `S` in bin `i`). -/
def tripleSets (P : Prm) (v : Fin I.n) (i j : ℕ) : Finset (Fin I.n) × Finset (Fin I.n) :=
  ( (nb I v).filter (fun w => inBin P.binM j (deg I Finset.univ w)),
    Finset.univ.filter (fun w => inBin P.binM i
      (deg I ((nb I v).filter (fun w => inBin P.binM j (deg I Finset.univ w))) w)) )

/-- All triples `(v, i, j)`. -/
def tripleList (P : Prm) : List (Fin I.n × ℕ × ℕ) :=
  (List.finRange I.n).flatMap fun v => (List.range (numBins P I.n)).flatMap fun i =>
    (List.range (numBins P I.n)).map fun j => (v, i, j)

/-- The run for one triple: Approx-IS on `G[T]` (P1 if large), else regularize `(S, T)` and run
at most `P.rounds` outer rounds with root `v`. -/
def tripleRun (P : Prm) (v : Fin I.n) (i j : ℕ) : Option (List ℤ) :=
  if Independent I (approxIS I P.lIS (tripleSets I P v i j).2) ∧
      I.n ≤ P.kk I.n * (approxIS I P.lIS (tripleSets I P v i j).2).card then
    some (1 :: encSet I (approxIS I P.lIS (tripleSets I P v i j).2))
  else
    rounds I P v P.rounds
      (regularize I (tripleSets I P v i j).1 (tripleSets I P v i j).2).1
      (regularize I (tripleSets I P v i j).1 (tripleSets I P v i j).2).2.1
      (regularize I (tripleSets I P v i j).1 (tripleSets I P v i j).2).2.2

end top

/-- **The algorithm.** Common-neighbour phase, then the first triple whose run succeeds;
`[0]` signals failure. -/
def alg (P : Prm) (I : Graph3) : List ℤ :=
  match commonPhase I P with
  | some out => out
  | none =>
    match (tripleList I P).findSome? (fun x => tripleRun I P x.1 x.2.1 x.2.2) with
    | some out => out
    | none => [0]

/-! ## Predicates used in the analysis -/

/-- Global conditions: `Ψ ≥ 1`, the multichromatic test is conclusive on sets of size `≥ Ψ`
(`2n ≤ kk² Ψ`), and no two distinct vertices have `Ψ` common neighbours. -/
def GlobalOK (P : Prm) (I : Graph3) : Prop :=
  1 ≤ P.psi I.n ∧ 2 * I.n ≤ P.kk I.n ^ 2 * P.psi I.n ∧
    ∀ u v : Fin I.n, u ≠ v → (nb I u ∩ nb I v).card < P.psi I.n

/-- A regular two-level structure with root `r0` (KTY24 §2–3, with the corrected constant 6):
`S ⊆ N(r0)`, `S, T ≠ ∅`, `δ > 0`, degrees `S → T` at least `Δ`, degrees `T → S` in `(δ, 6δ]`. -/
def RoundCore (I : Graph3) (r0 : Fin I.n) (S T : Finset (Fin I.n)) (δ : ℚ) (Δ : ℝ) : Prop :=
  S ⊆ nb I r0 ∧ S.Nonempty ∧ T.Nonempty ∧ 0 < δ ∧
    (∀ s ∈ S, Δ ≤ (deg I T s : ℝ)) ∧
    ∀ t ∈ T, (δ : ℝ) < (deg I S t : ℝ) ∧ (deg I S t : ℝ) ≤ 6 * (δ : ℝ)

end RecGaussColoring.Main.DN


