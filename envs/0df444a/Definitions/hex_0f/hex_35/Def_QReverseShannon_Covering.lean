-- Prove2me | Definitions.hex_0f.hex_35.Def_QReverseShannon_Covering
-- name    : QReverseShannon_Covering
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:10.546958+00:00
-- url     : https://prove2.me/theorems/0f356cc2-b32e-5532-ad2d-7a4fee8e4c1f
-- title:
--   Unweighted channels of regular bipartite graphs and the covering protocol channels $\tilde{\mathcal N}$ of Lemmas 7 and 8
-- statement:
--   For a graph $E\subseteq X\times Y$, $\Gamma(x)=\{y:(x,y)\in E\}$; $E$ is regular if every $x$ has degree $|E|/|X|$ and every $y$ degree $|E|/|Y|$; the unweighted channel is $\mathcal N(y|x)=1_{\Gamma(x)}(y)/|\Gamma(x)|$. For an ordered partition $\sigma:Y\simeq[r]\times[m]$ with blocks $Y_i$, Lemma 7's channel is $\tilde{\mathcal N}(y|x)=1_{\Gamma(x)}(y)/(r\,|\Gamma(x)\cap Y_{i(y)}|)$. For an injection $f:[r]\times[m]\hookrightarrow W$ with $W_i=\{f(i,j)\}$, Lemma 8's channel is $\tilde{\mathcal N}(y|x)=\frac1r\sum_i\sum_j1_{\Gamma_{XW}(x)}(w_{i,j})/|\Gamma_{XW}(x)\cap W_i|\cdot\mathcal N_2(y|w_{i,j})$ (p. 16).
--
--   **Formalization Note.** A uniformly random partition into $r$ blocks of size $m$ is a uniformly random bijection $Y\simeq[r]\times[m]$; $r$ disjoint ordered $m$-subsets are a uniformly random injection. When $\Gamma(x)$ misses a block, Alice cannot send and $\tilde{\mathcal N}(\cdot|x)$ is subnormalized, as the paper's formula gives.
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Sec. III-A, pp. 15-16

import Mathlib

/-!
# Unweighted channels of regular bipartite graphs and the covering protocols of Lemmas 7 and 8

Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Sec. III-A, pp. 15-16:

"Consider a regular bipartite graph with vertices divided into (X, Y) and with edges `E ⊂ X × Y`.
Since the graph is regular, every vertex in X has degree `|E|/|X|` and every vertex in Y has degree
`|E|/|Y|`. For x ∈ X, let `Γ(x) ⊂ Y` be its set of neighbors. … define `N(y|x)` to be
`1/|Γ(x)| = |X|/|E|` if `y ∈ Γ(x)` and 0 if not. … We call these channels 'unweighted'."

Lemma 7: "Choose a random partition of Y into subsets `Y_1, …, Y_r`, each of size m, and for y ∈ Y
define i(y) to be the index of the block containing y. Define
`Ñ(y|x) = 1_{Γ(x)}(y) / (r · |Γ(x) ∩ Y_{i(y)}|)`."

Lemma 8: "Choose disjoint sets `W_1, …, W_r ⊂ W` at random, each of size m. Let
`W_i = {w_{i,1}, …, w_{i,m}}`. … 1) Let i ∈ [r] be a uniformly chosen random number shared by Alice
and Bob. 2) Given input x, Alice chooses a random `w_{i,j} ∈ Γ(x) ∩ W_i` (assuming that one exists)
and transmits its index j ∈ [m] to Bob. 3) Bob outputs y with probability `N_2(y|w_{i,j})`."
(p. 16: `Ñ(y|x) = (1/r) ∑_i ∑_{w ∈ W_i} 1_{Γ_XW(x)}(w)/|Γ_XW(x) ∩ W_i| · N_2(y|w)`.)

A uniformly random ordered partition of Y into r blocks of size m is a uniformly random bijection
`Y ≃ [r] × [m]`; r disjoint ordered m-subsets of W are a uniformly random injection `[r] × [m] ↪ W`.
When `Γ(x)` misses a block, the protocol channel loses that block's mass (Alice cannot send), so
`Ñ(·|x)` is subnormalized there, as the paper's formula gives.
-/

namespace QReverseShannon

variable {X Y W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W]
  [DecidableEq W]

/-- Neighbourhood `Γ(x) = {y : (x, y) ∈ E}`. -/
def nbr (E : Finset (X × Y)) (x : X) : Finset Y := Finset.univ.filter fun y => (x, y) ∈ E

/-- Reverse neighbourhood `{x : (x, y) ∈ E}`. -/
def nbrInv (E : Finset (X × Y)) (y : Y) : Finset X := Finset.univ.filter fun x => (x, y) ∈ E

/-- The bipartite graph `E ⊆ X × Y` is **regular**: every `x` has degree `|E|/|X|` and every `y`
has degree `|E|/|Y|`. -/
def IsBiregular (E : Finset (X × Y)) : Prop :=
  (∀ x, (nbr E x).card * Fintype.card X = E.card) ∧
    (∀ y, (nbrInv E y).card * Fintype.card Y = E.card)

/-- The **unweighted channel** `N(y|x) = 1_{Γ(x)}(y)/|Γ(x)|` of a graph. -/
noncomputable def unw (E : Finset (X × Y)) (x : X) (y : Y) : ℝ :=
  if (x, y) ∈ E then 1 / ((nbr E x).card : ℝ) else 0

/-- Block `Y_i = {y : i(y) = i}` of the ordered partition `σ : Y ≃ [r] × [m]`. -/
def block {r m : ℕ} (σ : Y ≃ Fin r × Fin m) (i : Fin r) : Finset Y :=
  Finset.univ.filter fun y => (σ y).1 = i

/-- **Lemma 7's protocol channel** `Ñ(y|x) = 1_{Γ(x)}(y) / (r · |Γ(x) ∩ Y_{i(y)}|)`. -/
noncomputable def covTilde {r m : ℕ} (E : Finset (X × Y)) (σ : Y ≃ Fin r × Fin m) (x : X) (y : Y) : ℝ :=
  if (x, y) ∈ E then 1 / ((r : ℝ) * ((nbr E x ∩ block σ (σ y).1).card : ℝ)) else 0

/-- The `i`-th chosen subset `W_i = {f(i, j) : j ∈ [m]}`. -/
def chosen {r m : ℕ} (f : Fin r × Fin m ↪ W) (i : Fin r) : Finset W :=
  Finset.univ.image fun j : Fin m => f (i, j)

/-- **Lemma 8's protocol channel**: shared `i ∈ [r]` uniform, Alice sends the index `j` of a uniform
`w_{i,j} ∈ Γ_{XW}(x) ∩ W_i`, Bob outputs `y` with probability `N₂(y|w_{i,j})`:
`Ñ(y|x) = (1/r) ∑_i ∑_j 1_{Γ_{XW}(x)}(w_{i,j}) / |Γ_{XW}(x) ∩ W_i| · N₂(y|w_{i,j})`. -/
noncomputable def cov2Tilde {r m : ℕ} (Exw : Finset (X × W)) (N2 : W → Y → ℝ) (f : Fin r × Fin m ↪ W)
    (x : X) (y : Y) : ℝ :=
  (1 / (r : ℝ)) * ∑ i : Fin r, ∑ j : Fin m,
    (if (x, f (i, j)) ∈ Exw then 1 / ((nbr Exw x ∩ chosen f i).card : ℝ) else 0) * N2 (f (i, j)) y

end QReverseShannon


