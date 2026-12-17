-- Prove2me | Definitions.hex_38.hex_b9.Def_StratAnalogMech_Auctions
-- name    : StratAnalogMech_Auctions
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:20:30.108483+00:00
-- url     : https://prove2.me/theorems/38b95769-b323-50bc-b789-ad9841a11d0d
-- title:
--   The single-item auction environment, standard auctions, kPA(r), kEC(c), payment regularity, symmetric IPV priors and optimal revenue
-- statement:
--   **Example 3.** $I=\{1,\dots,N\}$, $\mathcal T_i=\mathbb R$, $Y=(I\cup\{\emptyset\})\times\mathbb R^I_+$, $u_i(t_i,(j,p))=t_i\mathbf 1\{j=i\}-p_i$.
--
--   **Definition 10.** A standard auction: (i) every bidder's action space is $[a,\infty)\cup\{\emptyset\}$ (common floor $a$), and $\emptyset$ never receives the good and pays nothing; (ii) whenever someone participates, the good goes to a highest participating bidder, ties broken uniformly; (iii) expected payments are nonnegative real numbers and symmetric under permutations of bidder labels.
--
--   **Definition 11.** $a_{(k)}$ is the $k$-th highest participating bid ($=$ the floor if fewer than $k$ participate). $k\mathrm{PA}(r)$: bids $\{\emptyset\}\cup[r,\infty)$, outcome $(\emptyset,0)$ if nobody participates, else $(w(a),a_{(k)}e_{w(a)})$. $k\mathrm{EC}(c)$: bids $\{\emptyset\}\cup\mathbb R_+$, outcome $(\emptyset,0)$ if nobody participates, else $(w(a),a_{(k)}e_{w(a)}+c\sum_i\mathbf 1\{a_i\ne\emptyset\}e_i)$. The winner $w(a)$ is uniform among the highest participating bidders.
--
--   **Definition 12.** Payment regularity: for every bidder $i$ and $a_{-i}$, the expected payments conditional on winning and on losing are continuous in $i$'s bid on the bids with which $i$ wins (resp. loses) with positive probability; and for every set of participants, $i$'s expected payment is locally bounded in the participating bids.
--
--   **Section 5.1.1.** A nonparticipation action never gives the good and never charges. A symmetric mechanism has a common action space with allocation probabilities and expected payments equivariant under bidder permutations; a symmetric equilibrium uses one strategy for all bidders. A symmetric IPV prior is $F^N$ (interim beliefs $F^{N-1}$) for $F$ absolutely continuous with support $[\underline v,\bar v]$, $0\le\underline v<\bar v<\infty$, density positive a.e. on $(\underline v,\bar v)$. $X$ attains optimal revenue in symmetric equilibrium for $F$ if a symmetric equilibrium of $X$ has expected revenue at least that of every equilibrium of every mechanism (standard Borel action spaces) offering every bidder a nonparticipation action.
--
--   **Formalization Note** $Y$ is $(\mathrm{Unit}\oplus\mathrm{Fin}\,N)\times(\mathrm{Fin}\,N\to\mathbb R_{\ge0})$ and a bid space is $\mathrm{Unit}\oplus[a,\infty)$. $a_{(k)}=\max_{|S|=k}\min_{i\in S}$ of the bid vector with nonparticipants set to the floor, which equals the printed definition because every bid is at least the floor. Standard auctions and symmetric mechanisms are stated through measurable identifications $e_i$ of the action spaces with the common one. Revenue is an $\mathbb R_{\ge0}\cup\{\infty\}$-valued lower integral (payments are nonnegative). The outcome kernels are proved measurable.
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Example 3, Definitions 10–12 and Section 5.1.1, pp. 13, 19–23

import Mathlib
import Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model
import Definitions.hex_97.hex_5f.Def_StratAnalogMech_Knowledge
import Definitions.hex_e2.hex_60.Def_StratAnalogMech_Relations

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StratAnalogMech

/-!
# The single-item auction environment and the auction formats of Section 5.1

Feffer and Tokarski, *Strategically Analogous Mechanisms*, arXiv:2605.12802v2: Example 3 (p. 13),
Definition 10 (standard auctions, p. 19), Definition 11 (`kPA(r)`, `kEC(c)`, pp. 19–20),
Section 5.1.1 (nonparticipation actions, symmetric IPV priors, optimal revenue, pp. 22–23) and
Definition 12 (payment regularity, p. 23).

**Formalization Note.**
* Environment (Example 3): agents `Fin N`, types `ℝ`, outcomes `Y = (I ∪ {∅}) × ℝ^I_+`, encoded as
  `(Unit ⊕ Fin N) × (Fin N → ℝ≥0)` (`Sum.inl ()` is "the good stays unassigned"),
  `u_i(t_i,(j,p)) = t_i 1{j = i} − p_i`. `N ≥ 2` is a hypothesis of every theorem.
* A bid space `{∅} ∪ [a, ∞)` is `Bid a = Unit ⊕ Set.Ici a` (`Sum.inl ()` is the nonparticipation
  action `∅`), with the sum σ-algebra (Borel on `[a, ∞)`, `∅` an atom).
* `kthBid k a b` is `a_{(k)}`: the `k`-th highest value of the vector whose `i`-th entry is `i`'s
  bid if `i` participates and the floor `a` otherwise; since every bid is at least the floor, this
  is the `k`-th highest participating bid, or the floor when fewer than `k` bidders participate
  (Definition 11). The `k`-th highest value of `x : Fin N → ℝ` is
  `max_{|S| = k} min_{i ∈ S} x_i` (`kthHighest`), for `1 ≤ k ≤ N`.
* "Ties are broken uniformly": the outcome is uniform over the highest participating bidders
  (`uniformOn`); with no participant the outcome is `(∅, 0)`. The outcome kernels are proved
  measurable here.
* Payments of `kPA(r)` and `kEC(c)` are nonnegative for `r, c ≥ 0`; they are coerced to `ℝ≥0` with
  `Real.toNNReal`, which is the identity on these values.
* A *standard auction* (Definition 10) is a mechanism of this environment whose action spaces are
  identified, by measurable bijections `e_i : A_i ≃ᵐ [a,∞) ∪ {∅}`, with a common bid space with
  floor `a ∈ ℝ`; conditions (i)–(iii) are stated in these coordinates. Strategic equivalence and
  analogy are invariant under such relabelling, so this is the paper's notion. "The vector of
  expected payments" in (iii) is a vector of real numbers: payments are integrable.
* A *symmetric mechanism* (Section 5.1.1; the paper gives no formal definition) has a common action
  space `B` (again via measurable bijections) and allocation probabilities and expected payments
  that are equivariant under permutations of bidder labels, the symmetry notion of
  Definition 10(iii). A symmetric equilibrium uses the same strategy `s : ℝ → Δ(B)` for every bidder.
* A symmetric IPV prior is `F^N` with interim beliefs `F^{N−1}` (independence), for a marginal `F`
  that is absolutely continuous with support `[v̲, v̄]`, `0 ≤ v̲ < v̄ < ∞`, and density positive
  a.e. on `(v̲, v̄)`.
* Revenue is the expected sum of payments, an `ℝ≥0∞`-valued lower integral (payments are
  nonnegative, so no integrability convention is needed). "Optimal" compares with every equilibrium
  of every mechanism of the environment with a nonparticipation action for every bidder, whose
  action spaces are standard Borel (footnote 2).
-/

section Helpers

/-- A lottery uniform over the finite set `W` of indices, with outcome `y w` at index `w`. -/
noncomputable def uniformOn {ι β : Type*} [MeasurableSpace β] (W : Finset ι) (y : ι → β) :
    Measure β :=
  ∑ w ∈ W, ((W.card : ℝ≥0∞)⁻¹) • Measure.dirac (y w)

lemma measurable_uniformOn_fixed {α ι β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (W : Finset ι) (y : ι → α → β) (hy : ∀ w, Measurable (y w)) :
    Measurable (fun a => uniformOn W (fun w => y w a)) := by
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  simp only [uniformOn, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hs]
  exact Finset.measurable_sum _ fun w _ =>
    measurable_const.mul ((measurable_const.indicator hs).comp (hy w))

lemma isProbabilityMeasure_uniformOn {ι β : Type*} [MeasurableSpace β] (W : Finset ι)
    (hW : W.Nonempty) (y : ι → β) : IsProbabilityMeasure (uniformOn W y) := by
  constructor
  simp only [uniformOn, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, measure_univ, mul_one, Finset.sum_const, nsmul_eq_mul]
  have h0 : (W.card : ℝ≥0∞) ≠ 0 := by simpa using hW.ne_empty
  exact ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _)

lemma measurable_of_countable_key {α κ β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace κ] [Countable κ] [MeasurableSingletonClass κ]
    (key : α → κ) (hkey : Measurable key) (g : κ → α → β) (hg : ∀ k, Measurable (g k)) :
    Measurable (fun a => g (key a) a) :=
  (measurable_from_prod_countable_left (f := fun p : α × κ => g p.2 p.1) hg).comp
    (measurable_id.prodMk hkey)

lemma measurable_decide_of_measurableSet {α : Type*} [MeasurableSpace α] (p : α → Prop)
    [DecidablePred p] (hp : MeasurableSet {a | p a}) : Measurable (fun a => decide (p a)) := by
  refine measurable_to_countable' fun b => ?_
  cases b
  · convert hp.compl using 1; ext a; simp
  · convert hp using 1; ext a; simp

end Helpers

/-- Outcomes of the single-item environment: the recipient (`Sum.inl ()` for "unassigned") and
the payment vector `p ∈ ℝ^I_+` (Example 3, p. 13). -/
abbrev AuctionOutcome (N : ℕ) : Type := (Unit ⊕ Fin N) × (Fin N → ℝ≥0)

/-- **Example 3** (p. 13). The single-item environment `(I, Y, ℝ^I, (u_i))`, `I = {1, …, N}`,
`u_i(t_i, (j, p)) = t_i 1{j = i} − p_i`. -/
noncomputable def auctionEnv (N : ℕ) : Environment (Fin N) (AuctionOutcome N) (fun _ => ℝ) where
  u i t y := t * (if y.1 = Sum.inr i then 1 else 0) - (y.2 i : ℝ)
  measurable_u i t := by
    have h1 : MeasurableSet {y : AuctionOutcome N | y.1 = Sum.inr i} := by
      have : MeasurableSet ({Sum.inr i} : Set (Unit ⊕ Fin N)) := by
        simpa using (MeasurableSet.inr_image (α := Unit) (measurableSet_singleton i))
      exact measurable_fst this
    refine (measurable_const.mul (Measurable.ite h1 measurable_const measurable_const)).sub ?_
    exact measurable_coe_nnreal_real.comp ((measurable_pi_apply i).comp measurable_snd)

/-- The bid space `{∅} ∪ [a, ∞)` (Definition 10(i)); `Sum.inl ()` is the nonparticipation action. -/
abbrev Bid (a : ℝ) : Type := Unit ⊕ Set.Ici a

/-- The nonparticipation action `∅`. -/
def Bid.none {a : ℝ} : Bid a := Sum.inl ()

/-- The value of a bid, with the floor `a` for nonparticipation. -/
def bidValue (a : ℝ) : Bid a → ℝ := Sum.elim (fun _ => a) (fun x => (x : ℝ))

lemma measurable_bidValue (a : ℝ) : Measurable (bidValue a) :=
  measurable_fun_sum measurable_const measurable_subtype_coe

lemma measurable_isRight {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (Sum.isRight : α ⊕ β → Bool) :=
  measurable_fun_sum measurable_const measurable_const

variable {N : ℕ}

/-- The participating bidders of a bid profile. -/
def participants {a : ℝ} (b : Fin N → Bid a) : Finset (Fin N) :=
  Finset.univ.filter (fun i => (b i).isRight = true)

/-- The highest participating bidders of a bid profile (Definition 10(ii)). -/
noncomputable def highestBidders {a : ℝ} (b : Fin N → Bid a) : Finset (Fin N) :=
  Finset.univ.filter (fun i => (b i).isRight = true ∧
    ∀ j, (b j).isRight = true → bidValue a (b j) ≤ bidValue a (b i))

/-- The `k`-th highest entry of `x : Fin N → ℝ`, `max_{|S| = k} min_{i ∈ S} x_i` (`1 ≤ k ≤ N`). -/
noncomputable def kthHighest (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  ⨆ S : {S : Finset (Fin N) // S.card = k}, ⨅ i : S.1, x i

/-- `a_{(k)}` (Definition 11): the `k`-th highest participating bid, the floor `a` if fewer than
`k` bidders participate. -/
noncomputable def kthBid (k : ℕ) (a : ℝ) (b : Fin N → Bid a) : ℝ :=
  kthHighest k (fun i => bidValue a (b i))

lemma measurable_kthBid (k : ℕ) (a : ℝ) : Measurable (kthBid (N := N) k a) := by
  unfold kthBid kthHighest
  refine Measurable.iSup fun S => Measurable.iInf fun i => ?_
  exact (measurable_bidValue a).comp (measurable_pi_apply _)

lemma measurableSet_isRight {a : ℝ} (i : Fin N) :
    MeasurableSet {b : Fin N → Bid a | (b i).isRight = true} :=
  (measurable_isRight.comp (measurable_pi_apply i)) (measurableSet_singleton true)

lemma measurableSet_mem_highestBidders {a : ℝ} (i : Fin N) :
    MeasurableSet {b : Fin N → Bid a | i ∈ highestBidders b} := by
  have : {b : Fin N → Bid a | i ∈ highestBidders b} =
      {b | (b i).isRight = true} ∩ ⋂ j, ({b | (b j).isRight = true}ᶜ ∪
        {b | bidValue a (b j) ≤ bidValue a (b i)}) := by
    ext b
    simp only [highestBidders, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j => (em _).elim (fun h => Or.inr (h2 j h)) Or.inl⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => (h2 j).resolve_left (not_not.mpr hj)⟩
  rw [this]
  refine (measurableSet_isRight i).inter (MeasurableSet.iInter fun j =>
    (measurableSet_isRight j).compl.union ?_)
  exact measurableSet_le ((measurable_bidValue a).comp (measurable_pi_apply j))
    ((measurable_bidValue a).comp (measurable_pi_apply i))

lemma highestBidders_nonempty {a : ℝ} (b : Fin N → Bid a) (h : ∃ i, (b i).isRight = true) :
    (highestBidders b).Nonempty := by
  obtain ⟨i₀, hi₀⟩ := h
  have hP : (participants b).Nonempty := ⟨i₀, by simp [participants, hi₀]⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (participants b) (fun i => bidValue a (b i)) hP
  refine ⟨i, ?_⟩
  simp only [participants, Finset.mem_filter, Finset.mem_univ, true_and] at hi hmax
  simp only [highestBidders, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hi, fun j hj => hmax j hj⟩

/-- A highest-participating-bid-wins rule with uniform tie-breaking and payment vector
`pay b w ∈ ℝ^I_+` when `w` wins at `b`; `(∅, 0)` when nobody participates. -/
noncomputable def hbwRule {a : ℝ} (pay : (Fin N → Bid a) → Fin N → (Fin N → ℝ≥0))
    (b : Fin N → Bid a) : Measure (AuctionOutcome N) :=
  if ∃ i, (b i).isRight = true then
    uniformOn (highestBidders b) (fun w => (Sum.inr w, pay b w))
  else Measure.dirac (Sum.inl (), 0)

lemma measurable_hbwRule {a : ℝ} (pay : (Fin N → Bid a) → Fin N → (Fin N → ℝ≥0))
    (hpay : ∀ w, Measurable (fun b => pay b w)) : Measurable (hbwRule pay) := by
  classical
  let key : (Fin N → Bid a) → (Fin N → Bool × Bool) :=
    fun b i => (decide (i ∈ highestBidders b), (b i).isRight)
  have hkey : Measurable key := by
    refine measurable_pi_lambda _ fun i => Measurable.prodMk ?_ ?_
    · exact measurable_decide_of_measurableSet _ (measurableSet_mem_highestBidders i)
    · exact measurable_isRight.comp (measurable_pi_apply i)
  let g : (Fin N → Bool × Bool) → (Fin N → Bid a) → Measure (AuctionOutcome N) :=
    fun k b => if ∃ i, (k i).2 = true then
      uniformOn (Finset.univ.filter fun i => (k i).1 = true) (fun w => (Sum.inr w, pay b w))
    else Measure.dirac (Sum.inl (), 0)
  have hg : ∀ k, Measurable (g k) := by
    intro k
    by_cases h : ∃ i, (k i).2 = true
    · simp only [g, h, if_true]
      exact measurable_uniformOn_fixed _ (fun w b => (Sum.inr w, pay b w))
        (fun w => measurable_const.prodMk (hpay w))
    · simp only [g, h, if_false]
      exact measurable_const
  have : hbwRule pay = fun b => g (key b) b := by
    funext b
    simp only [hbwRule, g, key, decide_eq_true_eq]
    congr 2
    ext i; simp
  rw [this]
  exact measurable_of_countable_key key hkey g hg

lemma isProbabilityMeasure_hbwRule {a : ℝ} (pay : (Fin N → Bid a) → Fin N → (Fin N → ℝ≥0))
    (b : Fin N → Bid a) : IsProbabilityMeasure (hbwRule pay b) := by
  unfold hbwRule
  split_ifs with h
  · exact isProbabilityMeasure_uniformOn _ (highestBidders_nonempty b h) _
  · infer_instance

/-- A highest-bid-wins mechanism with common bid space `[a, ∞) ∪ {∅}` and payment rule `pay`. -/
noncomputable def hbwMechanism (a : ℝ) (pay : (Fin N → Bid a) → Fin N → (Fin N → ℝ≥0))
    (hpay : ∀ w, Measurable (fun b => pay b w)) : Mechanism (auctionEnv N) where
  A := fun _ => Bid a
  Φ := ⟨hbwRule pay, measurable_hbwRule pay hpay⟩
  markov := ⟨fun b => isProbabilityMeasure_hbwRule pay b⟩

/-- **Definition 11(i)** (p. 20). The `k`-th-price auction with reserve `r`, `kPA(r)`: bids
`{∅} ∪ [r, ∞)`, outcome `(∅, 0)` if nobody participates, otherwise `(w(a), a_{(k)} e_{w(a)})` with the
winner uniform among the highest participating bidders. -/
noncomputable def kPA (N k : ℕ) (r : ℝ) : Mechanism (auctionEnv N) :=
  hbwMechanism r (fun b w => Pi.single w (kthBid k r b).toNNReal) (fun w => by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases h : j = w
    · subst h; simpa using (measurable_kthBid k r).real_toNNReal
    · simp [h])

/-- **Definition 11(ii)** (p. 20). The `k`-th-price auction with entry cost `c`, `kEC(c)`: bids
`{∅} ∪ ℝ_+`, outcome `(∅, 0)` if nobody participates, otherwise
`(w(a), a_{(k)} e_{w(a)} + c ∑_i 1{a_i ≠ ∅} e_i)`. -/
noncomputable def kEC (N k : ℕ) (c : ℝ) : Mechanism (auctionEnv N) :=
  hbwMechanism 0
    (fun b w => Pi.single w (kthBid k 0 b).toNNReal +
      fun i => if (b i).isRight = true then c.toNNReal else 0)
    (fun w => by
      refine measurable_pi_lambda _ fun j => Measurable.add ?_ ?_
      · by_cases h : j = w
        · subst h; simpa using (measurable_kthBid k 0).real_toNNReal
        · simp [h]
      · exact Measurable.ite (measurableSet_isRight j) measurable_const measurable_const)

/-- Agent `i` receives the good. -/
def wins (i : Fin N) : Set (AuctionOutcome N) := {y | y.1 = Sum.inr i}

/-- **Definition 10** (p. 19), in the coordinates `e_i : A_i ≃ᵐ [a,∞) ∪ {∅}`. -/
def IsStandardAuctionVia (X : Mechanism (auctionEnv N)) (a : ℝ) (e : ∀ i, X.A i ≃ᵐ Bid a) :
    Prop :=
  let Φ0 : (Fin N → Bid a) → Measure (AuctionOutcome N) :=
    fun b => X.Φ (fun i => (e i).symm (b i))
  -- (i) the nonparticipation action never receives the good and pays nothing
  (∀ (b : Fin N → Bid a) (i : Fin N), b i = Bid.none →
      Φ0 b {y | y.1 = Sum.inr i ∨ y.2 i ≠ 0} = 0) ∧
  -- (ii) whenever someone participates, the good goes to a highest participating bidder,
  -- ties broken uniformly
  (∀ b : Fin N → Bid a, (∃ i, (b i).isRight = true) → ∀ i,
      Φ0 b (wins i) = if i ∈ highestBidders b then ((highestBidders b).card : ℝ≥0∞)⁻¹ else 0) ∧
  -- (iii) expected payments are real numbers, nonnegative, and symmetric under permutations
  (∀ (b : Fin N → Bid a) (i : Fin N), Integrable (fun y => (y.2 i : ℝ)) (Φ0 b)) ∧
  (∀ (π : Equiv.Perm (Fin N)) (b : Fin N → Bid a) (i : Fin N),
      ∫ y, (y.2 i : ℝ) ∂(Φ0 (b ∘ π)) = ∫ y, (y.2 (π i) : ℝ) ∂(Φ0 b))

/-- **Definition 10** (p. 19). `X` is a standard auction (with some floor `a ∈ ℝ`). -/
def IsStandardAuction (X : Mechanism (auctionEnv N)) : Prop :=
  ∃ (a : ℝ) (e : ∀ i, X.A i ≃ᵐ Bid a), IsStandardAuctionVia X a e

/-- **Definition 12** (p. 23), in the coordinates of a standard auction: for every bidder `i`,
(i) own-bid continuity of the expected payment conditional on winning (resp. losing) on the set of
bids with which `i` wins (resp. loses) with positive probability, and (ii) joint local boundedness
of `i`'s expected payment in the participating bids, for every set of participants. -/
def IsPaymentRegularVia (X : Mechanism (auctionEnv N)) (a : ℝ) (e : ∀ i, X.A i ≃ᵐ Bid a) :
    Prop :=
  let Φ0 : (Fin N → Bid a) → Measure (AuctionOutcome N) :=
    fun b => X.Φ (fun i => (e i).symm (b i))
  let q : Fin N → (Fin N → Bid a) → ℝ := fun i b => (Φ0 b).real (wins i)
  let πw : Fin N → (Fin N → Bid a) → ℝ :=
    fun i b => (∫ y in wins i, (y.2 i : ℝ) ∂(Φ0 b)) / q i b
  let πl : Fin N → (Fin N → Bid a) → ℝ :=
    fun i b => (∫ y in (wins i)ᶜ, (y.2 i : ℝ) ∂(Φ0 b)) / (1 - q i b)
  let pay : Fin N → (Fin N → Bid a) → ℝ := fun i b => ∫ y, (y.2 i : ℝ) ∂(Φ0 b)
  (∀ (i : Fin N) (b : Fin N → Bid a),
      ContinuousOn (fun x : Set.Ici a => πw i (Function.update b i (Sum.inr x)))
        {x | 0 < q i (Function.update b i (Sum.inr x))} ∧
      ContinuousOn (fun x : Set.Ici a => πl i (Function.update b i (Sum.inr x)))
        {x | q i (Function.update b i (Sum.inr x)) < 1}) ∧
  (∀ (i : Fin N) (P : Finset (Fin N)) (x₀ : Fin N → Set.Ici a),
      ∃ U ∈ nhds x₀, ∃ M : ℝ, ∀ x ∈ U,
        |pay i (fun j => if j ∈ P then Sum.inr (x j) else Bid.none)| ≤ M)

/-- **Definition 12** (p. 23). `X` is a standard, payment-regular auction. -/
def IsStandardPaymentRegular (X : Mechanism (auctionEnv N)) : Prop :=
  ∃ (a : ℝ) (e : ∀ i, X.A i ≃ᵐ Bid a), IsStandardAuctionVia X a e ∧ IsPaymentRegularVia X a e

/-- `X` offers every bidder a nonparticipation action: an action which, when taken, never gives
her the good and never charges her (Section 5.1.1, pp. 22–23). -/
def HasNonparticipation (X : Mechanism (auctionEnv N)) : Prop :=
  ∀ i, ∃ o : X.A i, ∀ b : X.Profile, b i = o → X.Φ b {y | y.1 = Sum.inr i ∨ y.2 i ≠ 0} = 0

/-- `X` is symmetric via the identification `e_i : A_i ≃ᵐ B` of every bidder's action space with a
common space `B`: allocation probabilities and expected payments are equivariant under
permutations of bidder labels (Section 5.1.1). -/
def IsSymmetricVia (X : Mechanism (auctionEnv N)) (B : Type) [MeasurableSpace B]
    (e : ∀ i, X.A i ≃ᵐ B) : Prop :=
  ∀ (π : Equiv.Perm (Fin N)) (b : Fin N → B) (i : Fin N),
    X.Φ (fun j => (e j).symm ((b ∘ π) j)) (wins i) = X.Φ (fun j => (e j).symm (b j)) (wins (π i)) ∧
    ∫ y, (y.2 i : ℝ) ∂(X.Φ (fun j => (e j).symm ((b ∘ π) j))) =
      ∫ y, (y.2 (π i) : ℝ) ∂(X.Φ (fun j => (e j).symm (b j)))

/-- `X` is a symmetric mechanism (Section 5.1.1). -/
def IsSymmetric (X : Mechanism (auctionEnv N)) : Prop :=
  ∃ (B : Type) (_ : MeasurableSpace B) (e : ∀ i, X.A i ≃ᵐ B), IsSymmetricVia X B e

/-- The admissible marginals of Section 5.1.1 (p. 23): `F` is absolutely continuous, has support
`[lo, hi]` with `0 ≤ lo < hi < ∞`, and a positive density almost everywhere on `(lo, hi)`. -/
def IsAdmissibleMarginal (F : Measure ℝ) (lo hi : ℝ) : Prop :=
  IsProbabilityMeasure F ∧ F ≪ volume ∧ 0 ≤ lo ∧ lo < hi ∧ F (Set.Icc lo hi)ᶜ = 0 ∧
    ∀ᵐ x ∂(volume.restrict (Set.Ioo lo hi)), 0 < F.rnDeriv volume x

/-- The symmetric IPV prior `F^N` (Section 5.1.1), with interim beliefs `F^{N−1}`. -/
noncomputable def ipvPrior (N : ℕ) (F : Measure ℝ) [IsProbabilityMeasure F] :
    Prior (fun _ : Fin N => ℝ) where
  law := Measure.pi fun _ => F
  cond _ := Kernel.const ℝ (Measure.pi fun _ => F)

/-- Expected revenue `E_{t∼F} E_{a∼σ(t)} E_{y∼Φ(a)} ∑_i p_i` of `X` when bidders play `σ`. -/
noncomputable def revenue (X : Mechanism (auctionEnv N)) (F : Prior (fun _ : Fin N => ℝ))
    (σ : Strategy X) : ℝ≥0∞ :=
  ∫⁻ t, ∫⁻ a, ∫⁻ y, ∑ i, (y.2 i : ℝ≥0∞) ∂(X.Φ a) ∂(Measure.pi fun i => σ.σ i (t i)) ∂F.law

/-- `X` attains optimal revenue in symmetric equilibrium for the prior `F` (Section 5.1.1): for
some symmetric structure of `X`, a symmetric equilibrium (every bidder uses the same strategy
`s : ℝ → Δ(B)`) attains at least the expected revenue of every equilibrium of every mechanism of
the environment that offers every bidder a nonparticipation action (standard Borel action
spaces). -/
def AttainsOptimalRevenueSym (X : Mechanism (auctionEnv N)) (F : Prior (fun _ : Fin N => ℝ)) :
    Prop :=
  ∃ (B : Type) (_ : MeasurableSpace B) (e : ∀ i, X.A i ≃ᵐ B) (s : Kernel ℝ B)
    (_ : IsMarkovKernel s),
    IsSymmetricVia X B e ∧
      let σ : Strategy X :=
        { σ := fun i => Kernel.mapOfMeasurable s (e i).symm (e i).symm.measurable
          markov := fun i => by
            rw [Kernel.mapOfMeasurable_eq_map]; exact Kernel.IsMarkovKernel.map _ (e i).symm.measurable }
      IsBNE X F σ ∧
        ∀ (X' : Mechanism (auctionEnv N)), (∀ i, StandardBorelSpace (X'.A i)) →
          HasNonparticipation X' → ∀ σ' : Strategy X', IsBNE X' F σ' →
            revenue X' F σ' ≤ revenue X F σ

end StratAnalogMech


