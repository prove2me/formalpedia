-- Prove2me | Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified
-- name    : SqueezeSense_Simplified
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:06.667548+00:00
-- url     : https://prove2.me/theorems/9ec9d06b-3f7a-534e-a337-f0f089347410
-- title:
--   The simplified access model: unit-time, $T$-time and full-time trees, leaf densities, local laws, $f^{(u)}$, $A_\sigma^{(u)}$, $B_r$ and $\gamma_z$
-- statement:
--   **The simplified access model and the hierarchical tree representation (Sections H.3–H.4).** Every experiment returns a sample of $\mathcal N[(a\cdot m,b\cdot m),\,v_z\mathbb 1_2]$, $v_z=1/(10z^2)$, where $m$ collects the step-signal values on the experiment's bins and the rotation coefficients satisfy:
--
--   1. **Unit-time trees** (Condition 1): experiments of duration $d\in(0,1]$ inside one unit bin with $\sqrt{a^2+b^2}\le d$; leaves at the end of the bin.
--   2. **$T$-time trees** (Condition 2): experiments over $\tau\ge2$ integer bins inside the block with $a_j^2+b_j^2\le1$, or a unit-time tree attached to one bin; leaves at the end of the block.
--   3. **Full-time trees** (Condition 3): experiments over $\tau\ge2$ blocks with $a_j^2+b_j^2\le1$, or a $T$-time tree attached to one block; leaves (with the answer) at total depth $n$ blocks.
--
--   Any node may also draw a uniform sample of $[0,1]^2$. Experiments ending after the sensing time $S$ must have zero coefficients. The **leaf density** of a transcript is the product of the outcome densities along its branch; under i.i.d. blocks $q$ it is averaged over the signal. Integrals over transcripts are over the disjoint union of products of Lebesgue measures.
--
--   **Local quantities at a $T$-time-tree node** $u$ covering $t$ bins: the local law $p^{(u)}_\xi$ given the local bits $\xi$ ((H74) for Learning Parity; (H96), amplitude-averaged, for Hypothesis Testing; for $t=1$ the attached unit-time tree's leaf density), the Walsh coefficient $A^{(u)}_\sigma(y)=\mathbb E_\xi(-1)^{\xi\cdot\sigma}p^{(u)}_\xi(y)$, the local factor
--   $$f^{(u)}(y)=2^{-t}\,\mathbb E_\xi p^{(u)}_\xi(y)+(1-2^{-t})\,\mathbb E_{\sigma\neq0}\tfrac12\Big|\mathbb E_{\xi\cdot\sigma\equiv1}p^{(u)}_\xi(y)-\mathbb E_{\xi\cdot\sigma\equiv0}p^{(u)}_\xi(y)\Big|\qquad(H76),$$
--   the products of $f^{(u)}$ and of $|A^{(u)}_{s_i}|$ along a branch, the function $B_r(y)=\mathbb E_{\eta,b}(-1)^{|\eta|}\mathcal N[\sum_j(-1)^{\eta_j}b_jv_j,v_z\mathbb 1_2](y)$ (H108), and $\gamma_z=e^{-25z^2}/30$.
--
--   Problem 26's success probability averages, over $\bar s$ uniform non-zero, the probability of deciding $s\in\{0,\bar s\}$ (equiprobable) correctly.
--
--   **Formalization Note** Trees are inductive types; outcomes of attached sub-trees are their transcripts. Coin nodes model internal randomness (needed by Lemma 24's simulation).
-- source:
--   arXiv:2609.38678v1, Section H.3 (Conditions 1-3, Eqs. (H30)-(H39), pp. 53-55), Section H.4 (pp. 57-62), Problems 25-26 (p. 63), Eqs. (H59)-(H60), (H74)-(H76), (H96)-(H99), (H108), Lemma 46 (pp. 64-93)

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal

/-!
# The simplified access model and its hierarchical tree representation

Sections H.3–H.7 of arXiv:2609.38678v1. In the simplified access model every experiment returns a
sample of the isotropic Gaussian `N[(a·m, b·m), v·1₂]` on `ℝ²`, with `v = 1/(10 z²)`, where `m` is
the vector of (piecewise-constant) signal values on the experiment's interval and `(a, b)` are the
learner's rotation coefficients; the interval satisfies Condition 1 (inside one unit bin,
`√(a²+b²) ≤ duration`), Condition 2 (integer endpoints inside one block of length `T`,
`a_j² + b_j² ≤ 1`) or Condition 3 (endpoints at block boundaries, `a_j² + b_j² ≤ 1`).

The protocol is represented, as in Section H.4, by three nested kinds of trees: unit-time trees
(Condition 1 experiments inside one unit interval), `T`-time trees (Condition 2 experiments of
`τ ≥ 2` units, or a unit-time tree for one unit) and full-time trees (Condition 3 experiments
over `τ ≥ 2` blocks, or a `T`-time tree for one block). Besides experiments, a node may draw an
internal random sample (uniform on `[0,1]²`, density `coinDens`). A transcript is the list of
outcomes along a branch; every outcome law has a density with respect to Lebesgue measure (coin
outcomes: the indicator of `[0,1]²`), so leaf "probabilities" are densities on the transcript space
(the disjoint union over lengths of products of Lebesgue measures), as in the paper ("sums read as
integrals"). Times are absolute; `S` is the sensing time: an experiment that ends after `S` must
have zero rotation coefficients (it carries no information about the signal).
-/

namespace SqueezeSense

open MeasureTheory

/-- The covariance scale `1/(10 z²)` of the simplified access model (Lemma 24). -/
noncomputable def vz (z : ℝ) : ℝ := 1 / (10 * z ^ 2)

/-- `γ_z = e^{-25 z²}/30` (Lemma 46). -/
noncomputable def gammaZ (z : ℝ) : ℝ := Real.exp (-25 * z ^ 2) / 30

/-! ### Integration over transcript spaces -/

/-- Lebesgue integral of a non-negative function on `ℝ²`. -/
noncomputable def intE2 (g : E2 → ENNReal) : ENNReal := ∫⁻ y, g y

/-- Iterated integral over lists of length exactly `n`, from an integral on the entries. -/
noncomputable def iterInt {X : Type} (I : (X → ENNReal) → ENNReal) :
    ℕ → (List X → ENNReal) → ENNReal
  | 0, g => g []
  | n + 1, g => I fun x => iterInt I n fun l => g (x :: l)

/-- Integral over lists (the disjoint union over all lengths). -/
noncomputable def intList {X : Type} (I : (X → ENNReal) → ENNReal) (g : List X → ENNReal) :
    ENNReal :=
  ∑' n, iterInt I n g

/-- Integral over a sum type. -/
noncomputable def intSum {X Y : Type} (I : (X → ENNReal) → ENNReal)
    (J : (Y → ENNReal) → ENNReal) (g : X ⊕ Y → ENNReal) : ENNReal :=
  I (g ∘ Sum.inl) + J (g ∘ Sum.inr)

/-- Outcomes of a `T`-time-tree node: a point of `ℝ²` (Condition 2 experiment or coin) or the
transcript of an attached unit-time tree. -/
abbrev TOut := E2 ⊕ List E2

/-- Outcomes of a full-time-tree node: a point of `ℝ²` (Condition 3 experiment or coin) or the
transcript of an attached `T`-time tree. -/
abbrev FOut := E2 ⊕ List TOut

/-- Integral over unit-time-tree transcripts. -/
noncomputable def uInt (g : List E2 → ENNReal) : ENNReal := intList intE2 g

/-- Integral over `T`-time-tree transcripts. -/
noncomputable def tInt (g : List TOut → ENNReal) : ENNReal := intList (intSum intE2 uInt) g

/-- Integral over full-time-tree transcripts. -/
noncomputable def fInt (g : List FOut → ENNReal) : ENNReal := intList (intSum intE2 tInt) g

/-! ### Unit-time trees -/

/-- A unit-time tree: Condition 1 experiments `exp d a b` (duration `d`, rotation coefficients
`(a, b)`) inside one unit interval, coin nodes, and leaves. -/
inductive UTree
  | leaf
  | coin (next : E2 → UTree)
  | exp (d a b : ℝ) (next : E2 → UTree)

namespace UTree

/-- Density of a transcript when the signal on the unit interval equals `m`: the product of the
outcome densities `N[m(a, b), v·1₂]` along the branch (H54); `0` off the branches. -/
noncomputable def dens (v : ℝ) : UTree → ℝ → List E2 → ℝ
  | leaf, _, [] => 1
  | leaf, _, _ :: _ => 0
  | coin _, _, [] => 0
  | coin next, m, y :: ys => coinDens y * dens v (next y) m ys
  | exp _ _ _ _, _, [] => 0
  | exp _ a b next, m, y :: ys => g2 (vec2 (m * a) (m * b)) v y * dens v (next y) m ys

/-- Validity of a unit-time tree occupying `[t, tEnd]` (absolute times): Condition 1 for every
experiment (`0 < d`, `√(a² + b²) ≤ d`), leaves exactly at `tEnd`, and zero coefficients for any
experiment ending after the sensing time `S`. -/
def Valid (S tEnd : ℝ) : UTree → ℝ → Prop
  | leaf, t => t = tEnd
  | coin next, t => ∀ y, Valid S tEnd (next y) t
  | exp d a b next, t =>
      0 < d ∧ t + d ≤ tEnd ∧ Real.sqrt (a ^ 2 + b ^ 2) ≤ d ∧ (t + d ≤ S ∨ (a = 0 ∧ b = 0)) ∧
        ∀ y, Valid S tEnd (next y) (t + d)

end UTree

/-! ### `T`-time trees -/

/-- A `T`-time tree: Condition 2 experiments `cond2 τ a b` over `τ` unit bins, unit-time trees
attached to single bins, coin nodes, and leaves. -/
inductive TTree
  | leaf
  | coin (next : E2 → TTree)
  | cond2 (τ : ℕ) (a b : Fin τ → ℝ) (next : E2 → TTree)
  | unit (U : UTree) (next : List E2 → TTree)

namespace TTree

/-- Density of a transcript when the signal values are `m` (bin `i` has value `m i`) and the tree
starts at the integer time `t` (H53): product of the node outcome densities along the branch. -/
noncomputable def dens (v : ℝ) : TTree → (ℕ → ℝ) → ℕ → List TOut → ℝ
  | leaf, _, _, [] => 1
  | coin next, m, t, .inl y :: rest => coinDens y * dens v (next y) m t rest
  | cond2 τ a b next, m, t, .inl y :: rest =>
      g2 (vec2 (∑ j, a j * m (t + j)) (∑ j, b j * m (t + j))) v y * dens v (next y) m (t + τ) rest
  | unit U next, m, t, .inr ys :: rest => U.dens v (m t) ys * dens v (next ys) m (t + 1) rest
  | _, _, _, _ => 0

/-- Validity of a `T`-time tree occupying the integer times `[t, tEnd]`: Condition 2 experiments
have `τ ≥ 2` bins and `a_j² + b_j² ≤ 1`; attached unit-time trees are valid on `[t, t+1]`; leaves
are exactly at `tEnd`; experiments ending after `S` have zero coefficients. -/
def Valid (S : ℝ) (tEnd : ℕ) : TTree → ℕ → Prop
  | leaf, t => t = tEnd
  | coin next, t => ∀ y, Valid S tEnd (next y) t
  | cond2 τ a b next, t =>
      2 ≤ τ ∧ t + τ ≤ tEnd ∧ (∀ j, a j ^ 2 + b j ^ 2 ≤ 1) ∧
        (((t + τ : ℕ) : ℝ) ≤ S ∨ ∀ j, a j = 0 ∧ b j = 0) ∧ ∀ y, Valid S tEnd (next y) (t + τ)
  | unit U next, t =>
      t + 1 ≤ tEnd ∧ U.Valid S ((t + 1 : ℕ) : ℝ) (t : ℝ) ∧ ∀ ys, Valid S tEnd (next ys) (t + 1)

/-- A `T`-time tree for one block `[0, T]` (Section H.4.b). -/
def IsTTimeTree (T : ℕ) (B : TTree) : Prop := B.Valid (T : ℝ) T 0

end TTree

/-- Extending a block vector `x ∈ ℝ^T` by zeros to a sequence. -/
def extendBlock {T : ℕ} (x : Fin T → ℝ) (i : ℕ) : ℝ := if h : i < T then x ⟨i, h⟩ else 0

/-- Extending a bit string by `false`. -/
def extendBits {T : ℕ} (s : Fin T → Bool) (i : ℕ) : Bool := if h : i < T then s ⟨i, h⟩ else false

/-- The leaf distribution (density on transcripts) `P_q^(𝒯)` of a `T`-time tree for block `[0,T]`
when the block vector is drawn from `q`. -/
noncomputable def TTree.leafLaw (v : ℝ) {T : ℕ} (B : TTree) (q : ProbabilityMeasure (Fin T → ℝ))
    (l : List TOut) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (B.dens v (extendBlock x) 0 l) ∂(q : Measure (Fin T → ℝ))

/-! ### Full-time trees (the simplified access model) -/

/-- A full-time tree with answers in `α`: Condition 3 experiments `cond3 τ a b` over `τ` blocks
(`a i`, `b i` the coefficient vectors on the `i`-th block), `T`-time trees attached to single
blocks, coin nodes, and stopping leaves carrying the answer. -/
inductive FTree (T : ℕ) (α : Type)
  | stop (a : α)
  | coin (next : E2 → FTree T α)
  | cond3 (τ : ℕ) (a b : Fin τ → Fin T → ℝ) (next : E2 → FTree T α)
  | block (B : TTree) (next : List TOut → FTree T α)

namespace FTree

variable {T : ℕ} {α : Type}

/-- Density of a transcript of the full-time tree started at block `k`, for signal values `m`
(H52). -/
noncomputable def dens (v : ℝ) : FTree T α → (ℕ → ℝ) → ℕ → List FOut → ℝ
  | stop _, _, _, [] => 1
  | coin next, m, k, .inl y :: rest => coinDens y * dens v (next y) m k rest
  | cond3 τ a b next, m, k, .inl y :: rest =>
      g2 (vec2 (∑ i, ∑ j, a i j * m ((k + i) * T + j)) (∑ i, ∑ j, b i j * m ((k + i) * T + j)))
          v y * dens v (next y) m (k + τ) rest
  | block B next, m, k, .inr l :: rest => B.dens v m (k * T) l * dens v (next l) m (k + 1) rest
  | _, _, _, _ => 0

/-- The answer at the end of a transcript (`none` off the branches). -/
def ans : FTree T α → List FOut → Option α
  | stop a, [] => some a
  | coin next, .inl y :: rest => ans (next y) rest
  | cond3 _ _ _ next, .inl y :: rest => ans (next y) rest
  | block _ next, .inr l :: rest => ans (next l) rest
  | _, _ => none

/-- Validity of a full-time tree of total time depth `n` blocks started at block `k`: Condition 3
experiments span `τ ≥ 2` blocks with `a_j² + b_j² ≤ 1`; attached `T`-time trees are valid on their
block; leaves are exactly at depth `n`; experiments ending after the sensing time `S` have zero
coefficients. -/
def Valid (S : ℝ) (n : ℕ) : FTree T α → ℕ → Prop
  | stop _, k => k = n
  | coin next, k => ∀ y, Valid S n (next y) k
  | cond3 τ a b next, k =>
      2 ≤ τ ∧ k + τ ≤ n ∧ (∀ i j, a i j ^ 2 + b i j ^ 2 ≤ 1) ∧
        ((((k + τ) * T : ℕ) : ℝ) ≤ S ∨ ∀ i j, a i j = 0 ∧ b i j = 0) ∧
        ∀ y, Valid S n (next y) (k + τ)
  | block B next, k =>
      k + 1 ≤ n ∧ B.Valid S ((k + 1) * T) (k * T) ∧ ∀ l, Valid S n (next l) (k + 1)

/-- The leaf distribution of the full-time tree when the blocks are i.i.d. with law `q`. -/
noncomputable def leafLaw (v : ℝ) (F : FTree T α) (q : ProbabilityMeasure (Fin T → ℝ))
    (l : List FOut) : ENNReal :=
  ∫⁻ m, ENNReal.ofReal (F.dens v m 0 l) ∂(blockSignal T q)

/-- The reward `g(answer)` at the end of the transcript `l` (`0` off the branches). -/
noncomputable def ansVal (F : FTree T α) (g : α → ENNReal) (l : List FOut) : ENNReal :=
  (F.ans l).elim 0 g

/-- Indicator that the transcript `l` ends with an answer satisfying `good`. -/
noncomputable def ansInd (F : FTree T α) (good : α → Bool) (l : List FOut) : ENNReal :=
  (F.ans l).elim 0 fun a => if good a then 1 else 0

/-- Probability, under i.i.d. blocks with law `q`, that the answer satisfies `good`. -/
noncomputable def succProb (v : ℝ) (F : FTree T α) (q : ProbabilityMeasure (Fin T → ℝ))
    (good : α → Bool) : ENNReal :=
  fInt fun l => F.leafLaw v q l * F.ansInd good l

end FTree

/-- Success probability of a simplified-model protocol for Problem 26 (block laws `q s`): the
referee draws `s̄` uniform among non-zero strings and `s ∈ {0, s̄}` with probability `1/2`; the
answer `a` is applied to the revealed `s̄` (`true` = "`s = s̄`"). -/
noncomputable def succ26 (v : ℝ) {T : ℕ} (F : FTree T ((Fin T → Bool) → Bool))
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ)) : ENNReal :=
  avgNonzero (T := T) fun sbar =>
    (1 / 2 : ENNReal) *
      (F.succProb v (q (zeroStr T)) (fun a => !(a sbar)) + F.succProb v (q sbar) fun a => a sbar)

/-! ### Local quantities at the nodes of a `T`-time tree -/

/-- Local law (H74) at a Condition 2 node of the CV Learning Parity analysis: the block bits on the
node's `t` bins equal `ξ`, and the outcome density is `N[(a·ξ, b·ξ), v·1₂]`. -/
noncomputable def pParity (v : ℝ) {t : ℕ} (a b : Fin t → ℝ) (ξ : Fin t → Bool) (y : E2) : ℝ :=
  g2 (vec2 (∑ j, a j * bit (ξ j)) (∑ j, b j * bit (ξ j))) v y

/-- Local law at a unit node of the CV Learning Parity analysis: the leaf density of the attached
unit-time tree when the bin value is the bit `ξ`. -/
noncomputable def pParityUnit (v : ℝ) (U : UTree) (ξ : Fin 1 → Bool) (ys : List E2) : ℝ :=
  U.dens v (bit (ξ 0)) ys

/-- Uniform law on the amplitude box `[1/2, 3/2]^t`. -/
noncomputable def ampBox (t : ℕ) : Measure (Fin t → ℝ) :=
  Measure.pi fun _ : Fin t => (ampLaw : Measure ℝ)

/-- Local law (H96)/(H107) at a Condition 2 node of the CV Hypothesis Testing analysis: signs
`ξ`, amplitudes averaged: `E_b N[(Σ_j (-1)^{ξ_j} b_j a_j, Σ_j (-1)^{ξ_j} b_j d_j), v·1₂](y)`. -/
noncomputable def pHT (v : ℝ) {t : ℕ} (a d : Fin t → ℝ) (ξ : Fin t → Bool) (y : E2) : ℝ :=
  ∫ β, g2 (vec2 (∑ j, sgn (ξ j) * β j * a j) (∑ j, sgn (ξ j) * β j * d j)) v y ∂(ampBox t)

/-- Local law at a unit node of the CV Hypothesis Testing analysis: the leaf density of the
attached unit-time tree with bin value `(-1)^ξ b`, averaged over `b ∼ Unif[1/2, 3/2]`. -/
noncomputable def pHTUnit (v : ℝ) (U : UTree) (ξ : Fin 1 → Bool) (ys : List E2) : ℝ :=
  ∫ β, U.dens v (sgn (ξ 0) * β) ys ∂(ampLaw : Measure ℝ)

/-- The Walsh coefficient `A_σ(y) = E_{ξ ∈ {0,1}^t} (-1)^{ξ·σ} p_ξ(y)` (H78), (H99). -/
noncomputable def walsh {X : Type} {t : ℕ} (p : (Fin t → Bool) → X → ℝ) (σ : Fin t → Bool)
    (y : X) : ℝ :=
  avgAll fun ξ => walshSign ξ σ * p ξ y

/-- Average of `p_ξ(y)` over the `ξ` with `ξ · σ ≡ r (mod 2)`. -/
noncomputable def avgParityClass {X : Type} {t : ℕ} (p : (Fin t → Bool) → X → ℝ)
    (σ : Fin t → Bool) (r : Bool) (y : X) : ℝ :=
  (∑ ξ ∈ Finset.univ.filter (fun ξ => dotOdd ξ σ = r), p ξ y) /
    ((Finset.univ.filter fun ξ => dotOdd ξ σ = r).card : ℝ)

/-- The local factor (H76):
`f(y) = 2^{-t} E_ξ p_ξ(y) + (1 - 2^{-t}) E_{σ ≠ 0} ½ |E_{ξ·σ≡1} p_ξ(y) - E_{ξ·σ≡0} p_ξ(y)|`. -/
noncomputable def localF {X : Type} {t : ℕ} (p : (Fin t → Bool) → X → ℝ) (y : X) : ℝ :=
  (1 / (2 : ℝ) ^ t) * avgAll (fun ξ => p ξ y) +
    (1 - 1 / (2 : ℝ) ^ t) *
      avgNonzeroR (T := t) fun σ =>
        (1 / 2) * |avgParityClass p σ true y - avgParityClass p σ false y|

namespace TTree

/-- The product `Π_i f^{(u_{i-1})}(y_i)` of the local factors (H76) of the CV Learning Parity
analysis along the branch of the transcript `l` (a coin node contributes its density); `0` off the
branches. -/
noncomputable def fProd (v : ℝ) : TTree → List TOut → ℝ
  | leaf, [] => 1
  | coin next, .inl y :: rest => coinDens y * fProd v (next y) rest
  | cond2 _ a b next, .inl y :: rest => localF (pParity v a b) y * fProd v (next y) rest
  | unit U next, .inr ys :: rest => localF (pParityUnit v U) ys * fProd v (next ys) rest
  | _, _ => 0

/-- The product `Π_i |A^{(u_{i-1})}_{s_i}(y_i)|` of the Walsh coefficients (H99) of the CV
Hypothesis Testing analysis along the branch of `l`, where `s_i` is the restriction of `s` to the
bins of the `i`-th node (tree started at integer time `t`); a coin node contributes its density;
`0` off the branches. -/
noncomputable def walshProdHT (v : ℝ) (s : ℕ → Bool) : TTree → ℕ → List TOut → ℝ
  | leaf, _, [] => 1
  | coin next, t, .inl y :: rest => coinDens y * walshProdHT v s (next y) t rest
  | cond2 τ a d next, t, .inl y :: rest =>
      |walsh (pHT v a d) (fun j => s (t + j)) y| * walshProdHT v s (next y) (t + τ) rest
  | unit U next, t, .inr ys :: rest =>
      |walsh (pHTUnit v U) (fun _ => s t) ys| * walshProdHT v s (next ys) (t + 1) rest
  | _, _, _ => 0

end TTree

/-- The function `B_r(y) = E_{η, b} (-1)^{|η|} N[Σ_j (-1)^{η_j} b_j w_j, v_z·1₂](y)` of (H108),
`η` uniform on `{0,1}^r`, `b_j` i.i.d. uniform on `[1/2, 3/2]`. -/
noncomputable def Br (z : ℝ) (r : ℕ) (w : Fin r → E2) (y : E2) : ℝ :=
  avgAll (t := r) fun η =>
    (-1 : ℝ) ^ hw η * ∫ β, g2 (∑ j, (sgn (η j) * β j) • w j) (vz z) y ∂(ampBox r)

end SqueezeSense


