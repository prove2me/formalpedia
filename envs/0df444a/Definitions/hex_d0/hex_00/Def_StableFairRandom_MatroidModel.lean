-- Prove2me | Definitions.hex_d0.hex_00.Def_StableFairRandom_MatroidModel
-- name    : StableFairRandom_MatroidModel
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:22.46098+00:00
-- url     : https://prove2.me/theorems/d0002c83-d433-5f1b-8079-c10215b0a977
-- title:
--   Matroid-responsive valuations, partner reports and the order-defined choice
-- statement:
--   (Section 4.3, p. 18.)
--
--   * A nonempty family $F\subseteq 2^E$ is a **matroid** if it is hereditary and has the augmentation property ($|X|<|Y|$ gives $a\in Y\setminus X$ with $X\cup\{a\}\in F$).
--   * Weights $w$ on $E$ induce the weak order $\succsim$ on $E\cup\{\varnothing\}$ by $a\succsim a'\iff w_a\ge w_{a'}$, with $w_\varnothing=0$; $\succ$ and $\sim$ are its strict part and indifference.
--   * The **order-defined choice** $C_k(X)=\{Y\subseteq X: Y\in F_k$, no $a\in Y\cup\{\varnothing\}$, $a'\in X\setminus Y$ with $a'\succ_k a$ and $(Y\setminus\{a\})\cup\{a'\}\in F_k\}$.
--   * $w$ on $A_k\cup\{\varnothing\}$ is **consistent** with $\succsim_k$ if $w_\varnothing=0$, $w_a>w_{a'}$ whenever $a\succ_k a'$ and $w_a=w_{a'}$ whenever $a\sim_k a'$; $C^w_k(X)=\arg\max\{\sum_{a\in Y}w_a: Y\subseteq X, Y\in F_k\}$.
--   * The **matroid-responsive valuation** $v^w(x)=\sum_{a\in Y}w_a$ if $x=\chi_Y\in\{0,1\}^E$ with $Y\in F$, and $-\infty$ otherwise.
--   * A **binary matroid market**: acceptable pairs $A\subseteq I\times J$, matroids $F_i\subseteq 2^{J}$, $F_j\subseteq 2^{I}$ of acceptable partner sets, true weights (nonnegative on acceptable partners); each agent reports the order induced by its true weights. A weight profile $w=(w_k)$ gives the market of Section 2 with $q=1$ and valuations $v^{w_k}_k$; the true market uses the true weights.
--
--   **Formalization Note** The binary model is an instance of the general market (q = 1); since every set in $F_k$ consists of acceptable partners, any bundle using an omitted pair has value $-\infty$, which forces omitted pairs to zero allocation, and the stability and fairness notions are literally those of Section 2. Matroids use the page's axioms (not Mathlib's `Matroid`).
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Section 4.3, pp. 18–19

import Mathlib
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market

/-!
# Matroid-responsive valuations, partner reports and the order-defined choice `C_k`

Imamura and Kawase, arXiv:2606.18574v2, Section 4.3 (pp. 18–19).

**Formalization Note.**
* A family `F ⊆ 2^E` is a `Set (Finset E)`; the matroid axioms are the page's (nonempty,
  hereditary, augmentation), not Mathlib's `Matroid`.
* `A_k ∪ {∅}` is `Option E`, `none` being the outside option `∅` with weight `w_∅ = 0`.
* The binary market (q = 1) with acceptable pairs `A ⊆ I × J` is an instance of the general
  `Market` of Section 2: valuation `−∞` outside `{0,1}^{A_k}`, outside `F_k`, and (because each
  `F_k` consists of sets of acceptable partners) on every bundle using an omitted pair, which
  forces omitted pairs to zero allocation. Stability and fairness are therefore literally
  `Market.DSEAS` etc. of the induced market.
-/

namespace StableFairRandom

/-- A **matroid** (p. 18): a nonempty family `F ⊆ 2^E` with (i) `X ∈ F, Y ⊆ X ⟹ Y ∈ F` and
(ii) `X, Y ∈ F, |X| < |Y| ⟹ ∃ a ∈ Y \ X, X ∪ {a} ∈ F`. -/
structure IsMatroidFamily {E : Type*} [DecidableEq E] (F : Set (Finset E)) : Prop where
  nonempty : F.Nonempty
  hereditary : ∀ X ∈ F, ∀ Y, Y ⊆ X → Y ∈ F
  augment : ∀ X ∈ F, ∀ Y ∈ F, X.card < Y.card → ∃ a ∈ Y, a ∉ X ∧ insert a X ∈ F

/-- A weight vector on `A_k` extended to `A_k ∪ {∅}` by `w_∅ = 0`. -/
def optW {E : Type*} (w : E → ℝ) : Option E → ℝ
  | none => 0
  | some a => w a

/-- The weak order `≿_k` over `A_k ∪ {∅}` induced by weights `w` (p. 18):
`a ≿ a′ ⟺ w_a ≥ w_{a′}`, with `w_∅ = 0`. -/
def reportOf {E : Type*} (w : E → ℝ) (a a' : Option E) : Prop :=
  optW w a' ≤ optW w a

/-- Strict part `a ≻ a′`: `a ≿ a′` and not `a′ ≿ a`. -/
def StrictPref {E : Type*} (R : Option E → Option E → Prop) (a a' : Option E) : Prop :=
  R a a' ∧ ¬ R a' a

/-- Indifference `a ∼ a′`: `a ≿ a′` and `a′ ≿ a`. -/
def IndiffPref {E : Type*} (R : Option E → Option E → Prop) (a a' : Option E) : Prop :=
  R a a' ∧ R a' a

/-- `Y \ {a}` with `Y \ {∅} = Y`. -/
def eraseOpt {E : Type*} [DecidableEq E] (Y : Finset E) : Option E → Finset E
  | none => Y
  | some a => Y.erase a

/-- The **order-defined deterministic choice correspondence** (p. 18):
`C_k(X) = {Y ⊆ X : Y ∈ F_k, ∄ a ∈ Y ∪ {∅}, a′ ∈ X \ Y with a′ ≻_k a and
(Y \ {a}) ∪ {a′} ∈ F_k}`. -/
def orderChoice {E : Type*} [DecidableEq E] (F : Set (Finset E))
    (R : Option E → Option E → Prop) (X : Finset E) : Set (Finset E) :=
  {Y | Y ⊆ X ∧ Y ∈ F ∧
    ¬ ∃ a : Option E, (∀ b, a = some b → b ∈ Y) ∧
      ∃ a' ∈ X, a' ∉ Y ∧ StrictPref R (some a') a ∧ insert a' (eraseOpt Y a) ∈ F}

/-- A weight vector `w` on `A_k ∪ {∅}` **consistent with** the report `≿_k` (p. 18), where
`A_k` is the set `S` of `k`'s potential partners: `w_∅ = 0`, `w_a > w_{a′}` whenever `a ≻_k a′`
and `w_a = w_{a′}` whenever `a ∼_k a′` (`a, a′ ∈ A_k ∪ {∅}`). -/
def IsConsistentWeight {E : Type*} (R : Option E → Option E → Prop) (S : Set E)
    (w : Option E → ℝ) : Prop :=
  w none = 0 ∧
    ∀ a a' : Option E, (∀ b, a = some b → b ∈ S) → (∀ b, a' = some b → b ∈ S) →
      (StrictPref R a a' → w a' < w a) ∧ (IndiffPref R a a' → w a = w a')

/-- The deterministic choice correspondence induced by `v^w_k` (p. 18):
`C^w_k(X) = argmax {Σ_{a ∈ Y} w_a : Y ⊆ X, Y ∈ F_k}`. -/
def weightChoice {E : Type*} (F : Set (Finset E)) (w : Option E → ℝ) (X : Finset E) :
    Set (Finset E) :=
  {Y | Y ⊆ X ∧ Y ∈ F ∧ ∀ Y', Y' ⊆ X → Y' ∈ F → ∑ a ∈ Y', w (some a) ≤ ∑ a ∈ Y, w (some a)}

/-- The partner set `{a : x_a = 1}` of a binary bundle. -/
def onesOf {E : Type*} [Fintype E] (x : E → ℤ) : Finset E :=
  open Classical in Finset.univ.filter (fun e => x e = 1)

/-- A **matroid-responsive valuation** (p. 18) on bundles `x ∈ ℤ^E`: `v(Y) = Σ_{a ∈ Y} w_a`
if `x = χ_Y ∈ {0,1}^E` with `Y ∈ F`, and `−∞` otherwise (subsets identified with indicator
vectors, `−∞` outside `{0,1}^E`). -/
noncomputable def matroidVal {E : Type*} [Fintype E] (F : Set (Finset E)) (w : E → ℝ)
    (x : E → ℤ) : WithBot ℝ :=
  open Classical in
  if (∀ e, x e = 0 ∨ x e = 1) ∧ onesOf x ∈ F then ((∑ e ∈ onesOf x, w e : ℝ) : WithBot ℝ)
  else ⊥

/-- A **binary market with matroid-responsive valuations** (Section 4.3, p. 18): acceptable
pairs `acc ⊆ I × J`, matroids `FW i ⊆ 2^J` and `FF j ⊆ 2^I` of feasible partner sets, and the
true (unreported) weights `wW i : J → ℝ`, `wF j : I → ℝ`. -/
structure MatroidMarket (I J : Type*) where
  acc : Set (I × J)
  FW : I → Set (Finset J)
  FF : J → Set (Finset I)
  wW : I → J → ℝ
  wF : J → I → ℝ

/-- A weight profile `w = (w_k)_{k ∈ I ∪ J}` on `A_k ∪ {∅}` (`Option`). -/
structure WeightProfile (I J : Type*) where
  pW : I → Option J → ℝ
  pF : J → Option I → ℝ

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Standing assumptions of Section 4.3 (p. 18): each `F_k` is a matroid of sets of acceptable
partners (`F_k ⊆ 2^{A_k}`), and the true weights are nonnegative on `A_k`. -/
def MatroidMarket.IsValid (MM : MatroidMarket I J) : Prop :=
  (∀ i, IsMatroidFamily (MM.FW i) ∧ (∀ X ∈ MM.FW i, ∀ j ∈ X, (i, j) ∈ MM.acc) ∧
      ∀ j, (i, j) ∈ MM.acc → 0 ≤ MM.wW i j) ∧
    (∀ j, IsMatroidFamily (MM.FF j) ∧ (∀ X ∈ MM.FF j, ∀ i ∈ X, (i, j) ∈ MM.acc) ∧
      ∀ i, (i, j) ∈ MM.acc → 0 ≤ MM.wF j i)

/-- Worker `i`'s report `≿_i` over `A_i ∪ {∅}`, induced by her true weights. -/
def MatroidMarket.reportW (MM : MatroidMarket I J) (i : I) : Option J → Option J → Prop :=
  reportOf (MM.wW i)

/-- Firm `j`'s report `≿_j` over `A_j ∪ {∅}`, induced by its true weights. -/
def MatroidMarket.reportF (MM : MatroidMarket I J) (j : J) : Option I → Option I → Prop :=
  reportOf (MM.wF j)

/-- A weight profile **consistent** with every agent's report (p. 19: "consistent weight
profile"). -/
def MatroidMarket.IsConsistentProfile (MM : MatroidMarket I J) (w : WeightProfile I J) :
    Prop :=
  (∀ i, IsConsistentWeight (MM.reportW i) {j | (i, j) ∈ MM.acc} (w.pW i)) ∧
    ∀ j, IsConsistentWeight (MM.reportF j) {i | (i, j) ∈ MM.acc} (w.pF j)

/-- The true weight profile `(w_k)` (extended by `w_∅ = 0`). -/
def MatroidMarket.trueProfile (MM : MatroidMarket I J) : WeightProfile I J where
  pW := fun i => optW (MM.wW i)
  pF := fun j => optW (MM.wF j)

/-- The market of Section 2 with `q = 1` and valuations `v^{w_k}_k` (p. 18): the general
model instance on which stability and fairness are evaluated. -/
noncomputable def MatroidMarket.toMarket (MM : MatroidMarket I J) (w : WeightProfile I J) :
    Market I J where
  q := 1
  vW := fun i => matroidVal (MM.FW i) (fun j => w.pW i (some j))
  vF := fun j => matroidVal (MM.FF j) (fun i => w.pF j (some i))

/-- The true market `(I, J, (v_k))`, `v_k = v^{w_k}_k` for the true weights. -/
noncomputable def MatroidMarket.trueMarket (MM : MatroidMarket I J) : Market I J :=
  MM.toMarket MM.trueProfile

/-- Worker `i`'s order-defined choice correspondence `C_i` (p. 18), from her report and her
matroid. -/
def MatroidMarket.choiceW (MM : MatroidMarket I J) (i : I) (X : Finset J) : Set (Finset J) :=
  orderChoice (MM.FW i) (MM.reportW i) X

/-- Firm `j`'s order-defined choice correspondence `C_j` (p. 18). -/
def MatroidMarket.choiceF (MM : MatroidMarket I J) (j : J) (X : Finset I) : Set (Finset I) :=
  orderChoice (MM.FF j) (MM.reportF j) X

end StableFairRandom


