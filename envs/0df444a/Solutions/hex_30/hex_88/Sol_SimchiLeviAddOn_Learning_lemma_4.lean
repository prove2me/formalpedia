-- Prove2me | solution 1 for SimchiLeviAddOn.Learning.lemma_4
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:22:12.420239+00:00
-- url     : https://prove2.me/submissions/4529695f-42c8-4681-95f1-17a9d8de8d91

import Definitions.hex_dc.hex_c6.Def_SimchiLeviAddOn_Learning_Online

open scoped BigOperators ENNReal
open Filter SimchiLeviAddOn.Learning

namespace CEx

noncomputable abbrev X : Market where
  N := 1
  M := 1
  nc := 1
  ns := 2
  na := 1
  S := 1
  hN := by norm_num
  hM := by norm_num
  hc := by norm_num
  hs := by norm_num
  ha := by norm_num
  core := fun _ => 0
  original := fun s => (s.val : ℝ) + 1
  discount := fun _ => 0
  core_nonneg := fun _ => le_refl _
  original_nonneg := fun _ => by positivity
  discount_nonneg := fun _ => le_refl _
  core_injective := fun a b _ => Subsingleton.elim a b
  original_injective := fun a b h => by
    simp only [add_left_inj, Nat.cast_inj] at h; exact Fin.ext h
  discount_injective := fun a b _ => Subsingleton.elim a b

@[simp] lemma X_N : X.N = 1 := rfl
@[simp] lemma X_M : X.M = 1 := rfl
@[simp] lemma X_nc : X.nc = 1 := rfl
@[simp] lemma X_ns : X.ns = 2 := rfl
@[simp] lemma X_na : X.na = 1 := rfl
@[simp] lemma X_S : X.S = 1 := rfl
@[simp] lemma X_core (p) : X.core p = 0 := rfl
@[simp] lemma X_original (p) : X.original p = (p.val : ℝ) + 1 := rfl
@[simp] lemma X_discount (p) : X.discount p = 0 := rfl

def d : Tables X := fun k => match k with
  | .core _ _ => 0
  | .primary _ _ => 1
  | .discounted _ _ => 0
  | .ordinary _ _ => 0

lemma hd : IsDemand X d := by
  intro k; cases k <;> simp [d]

def pBad : Policy X := ⟨fun _ => (0 : Fin 1), fun _ => (0 : Fin 2), fun _ => (0 : Fin 1), fun _ => false⟩
def pGood : Policy X := ⟨fun _ => (0 : Fin 1), fun _ => (1 : Fin 2), fun _ => (0 : Fin 1), fun _ => false⟩

lemma feas (p : Policy X) (hp : ∀ m, p.selected m = false) : Feasible X p := by
  refine ⟨?_, ?_⟩
  · simp [selectedCount, hp]
  · intro m; simp; positivity

lemma hX : Operational X := ⟨pBad, feas _ (fun _ => rfl)⟩

lemma rev_eq (p : Policy X) : revenue X d p = (p.original 0).val + 1 := by
  simp [revenue, primarySupport, coreDemand, addonSupport, d]

lemma opt_ge : 2 ≤ optimum X d := by
  apply le_csSup
  · exact (Set.finite_range (revenue X d)).bddAbove.mono (by rintro v ⟨p, _, rfl⟩; exact ⟨p, rfl⟩)
  · refine ⟨pGood, feas _ (fun _ => rfl), ?_⟩
    rw [rev_eq]; simp [pGood]; norm_num


lemma exists_witness (u : Tables X) (γ : ℝ) : ∃ w : SupportWitness X, IsSupportWitness X u γ w := by
  choose o ho using fun m : Fin X.M => Finite.exists_max (fun s : Fin X.ns => ordinaryScore X u γ m s)
  choose q hq using fun m : Fin X.M =>
    Finite.exists_max (fun q : Fin X.ns × Fin X.na => discountScore X u γ m q.1 q.2)
  refine ⟨⟨o, fun m => (q m).1, fun m => (q m).2, Equiv.refl _⟩, ?_, ?_, ?_, ?_⟩
  · intro m s; exact ho m s
  · intro m; simp; positivity
  · intro m s a _; exact hq m (s, a)
  · intro i j _; rw [Subsingleton.elim i j]

lemma dp_ok (u : Tables X) (K : ℕ) (w : OfflineChoices X K) (p : Policy X) (n : Fin X.N) :
    dp X u K w ((List.finRange X.N).drop n.val) (gridBefore X K w p n.val) =
        u (.core n (p.core n)) * X.core (p.core n) +
          dp X u K w ((List.finRange X.N).drop (n.val + 1))
            (gridBefore X K w p n.val + (w.rounded n (p.core n)).val) := by
  have hn : n = 0 := Subsingleton.elim _ _
  have hc : p.core n = 0 := Subsingleton.elim _ _
  subst hn
  rw [hc]
  have hf : List.finRange X.N = [0] := by simp [List.finRange_succ]
  rw [hf]
  simp [dp, gridBefore, Set.range_unique]

lemma exists_rounded (u : Tables X) (K : ℕ) : ∃ r : Fin X.N → Fin X.nc → Fin (K + 1),
    ∀ (n : Fin X.N) (p : Fin X.nc) (q : Fin (K + 1)),
    |u (.core n p) - (r n p : ℕ) / (K : ℝ)| ≤ |u (.core n p) - (q : ℕ) / (K : ℝ)| := by
  choose r hr using fun n : Fin X.N => fun p : Fin X.nc =>
    Finite.exists_min (fun q : Fin (K + 1) => |u (.core n p) - (q : ℕ) / (K : ℝ)|)
  exact ⟨r, hr⟩

lemma exists_offline (u : Tables X) (K : ℕ) : ∃ p, IsOfflineOutput X u K p := by
  obtain ⟨r, hr⟩ := exists_rounded u K
  choose sw hsw using fun j : ℕ => exists_witness u ((j : ℝ) / K)
  let w : OfflineChoices X K := ⟨r, sw⟩
  let j := (r 0 0).val
  let γ : ℝ := (j : ℝ) / K
  let z := sw j
  let p : Policy X := ⟨fun _ => 0, fun m => if chosen X u γ z m then z.original m else z.ordinary m,
    fun m => z.discount m, fun m => chosen X u γ z m⟩
  have hg : gridBefore X K w p X.N = j := by simp [gridBefore, w, p, j]
  refine ⟨p, w, ⟨hr, fun j _ => hsw j⟩, dp_ok u K w p, ?_⟩
  simp only [hg]
  intro m
  exact ⟨rfl, rfl, fun _ => rfl⟩


noncomputable def uOf (h : History X) : Tables X := by
  classical
  exact fun k => if count h k = 0 then 0 else
    min 1 (empirical h k + Real.sqrt (2 * Real.log (h.length + 1) / count h k))

lemma empirical_nonneg (h : History X) (k) : 0 ≤ empirical h k := by
  unfold empirical; split_ifs <;> positivity

lemma uOf_ucb (h : History X) : UCBCompatible X h (uOf h) := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · unfold uOf; split_ifs
    · simp
    · exact ⟨le_min zero_le_one (add_nonneg (empirical_nonneg h k) (Real.sqrt_nonneg _)),
        min_le_left _ _⟩
  · unfold uOf; rw [if_neg hk.ne']

lemma allowed_exists (ε : ℝ) (h : History X) : ∃ p, AllowedPolicy X ε h p := by
  unfold AllowedPolicy
  split_ifs
  · obtain ⟨p, hp⟩ := exists_offline (uOf h) (resolution ε (h.length + 1))
    exact ⟨p, uOf h, uOf_ucb h, hp⟩
  · cases hl : h.getLast? with
    | none => exact ⟨pBad, by simp⟩
    | some r => exact ⟨r.policy, by simp⟩

def oStar : Observation X := ⟨fun _ => false, fun _ => true, fun _ _ => false⟩

def Good (h : History X) : Prop := ∀ r ∈ h, r.policy = pBad ∧ r.observation = oStar

def rec0 : Record X := ⟨pBad, oStar, false⟩

lemma opp_good (r : Record X) (hr : r.policy = pBad ∧ r.observation = oStar) (k) :
    opportunities r k = opportunities rec0 k := by
  obtain ⟨p, o, s⟩ := r; simp at hr; obtain ⟨rfl, rfl⟩ := hr; rfl

lemma succ_good (r : Record X) (hr : r.policy = pBad ∧ r.observation = oStar) (k) :
    successes r k = successes rec0 k := by
  obtain ⟨p, o, s⟩ := r; simp at hr; obtain ⟨rfl, rfl⟩ := hr; rfl

lemma count_good (h : History X) (hh : Good h) (k) : count h k = h.length * opportunities rec0 k := by
  unfold count
  rw [List.map_congr_left (fun r hr => opp_good r (hh r hr) k)]
  simp

lemma ssum_good (h : History X) (hh : Good h) (k) :
    (h.map (fun r => successes r k)).sum = h.length * successes rec0 k := by
  rw [List.map_congr_left (fun r hr => succ_good r (hh r hr) k)]
  simp

lemma succ_eq (k : Parameter X) : (successes rec0 k : ℝ) = opportunities rec0 k * d k := by
  cases k with
  | core n q =>
    simp [successes, opportunities, associated, rec0, pBad, oStar, d, bit]
  | primary m q =>
    fin_cases m; fin_cases q <;>
      simp [successes, opportunities, associated, rec0, pBad, oStar, d, bit]
  | discounted m q =>
    simp [successes, opportunities, associated, rec0, pBad, oStar, d, bit]
  | ordinary m q =>
    simp [successes, opportunities, associated, rec0, pBad, oStar, d, bit, corePurchases]


lemma emp_good (h : History X) (hh : Good h) (k) (hk : count h k ≠ 0) : empirical h k = d k := by
  unfold empirical
  rw [if_neg hk, ssum_good h hh, count_good h hh]
  rw [count_good h hh] at hk
  push_cast
  rw [succ_eq]
  have : (h.length : ℝ) * opportunities rec0 k ≠ 0 := by exact_mod_cast hk
  rw [← mul_assoc, mul_comm _ (d k), mul_div_assoc, div_self this, mul_one]

lemma opp_zero_ord (m s) : opportunities rec0 (.ordinary m s) = 0 := by
  simp [opportunities, associated, rec0, pBad, oStar, bit, corePurchases]
lemma opp_zero_disc (m a) : opportunities rec0 (.discounted m a) = 0 := by
  simp [opportunities, associated, rec0, pBad]
lemma opp_zero_prim (m) : opportunities rec0 (.primary m (1 : Fin 2)) = 0 := by
  simp [opportunities, associated, rec0, pBad]

lemma good_take (h : History X) (hh : Good h) (i : ℕ) : Good (h.take i) :=
  fun r hr => hh r (List.mem_of_mem_take hr)

lemma allowed_bad (ε : ℝ) (h : History X) (hh : Good h) : AllowedPolicy X ε h pBad := by
  unfold AllowedPolicy
  split_ifs
  · refine ⟨uOf h, uOf_ucb h, ?_⟩
    have hu : ∀ k, count h k = 0 → uOf h k = 0 := fun k hk => by simp [uOf, hk]
    have uo : ∀ m s, uOf h (.ordinary m s) = 0 := fun m s =>
      hu _ (by rw [count_good h hh, opp_zero_ord]; simp)
    have ud : ∀ m a, uOf h (.discounted m a) = 0 := fun m a =>
      hu _ (by rw [count_good h hh, opp_zero_disc]; simp)
    have up : ∀ m, uOf h (.primary m (1 : Fin 2)) = 0 := fun m =>
      hu _ (by rw [count_good h hh, opp_zero_prim]; simp)
    have u0 : ∀ m, 0 ≤ uOf h (.primary m (0 : Fin 2)) := fun m => ((uOf_ucb h).1 _).1
    obtain ⟨r, hr⟩ := exists_rounded (uOf h) (resolution ε (h.length + 1))
    let wB : SupportWitness X := ⟨fun _ => (0 : Fin 2), fun _ => (0 : Fin 2), fun _ => (0 : Fin 1),
      Equiv.refl _⟩
    have hw : ∀ γ, IsSupportWitness X (uOf h) γ wB := by
      intro γ
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m s; fin_cases s <;> simp [ordinaryScore, wB, uo, up, u0]
      · intro m; simp [wB]
      · intro m s a _; fin_cases s <;> simp [discountScore, wB, ud, up, u0]
      · intro i j _; rw [Subsingleton.elim i j]
    let w : OfflineChoices X (resolution ε (h.length + 1)) := ⟨r, fun _ => wB⟩
    refine ⟨w, ⟨hr, fun j _ => hw _⟩, dp_ok _ _ w pBad, ?_⟩
    have hc : ∀ γ m, chosen X (uOf h) γ wB m = false := by
      intro γ m
      simp [chosen, gain, discountScore, ordinaryScore, wB, uo, ud]
    intro j γ z m
    have hz : z = wB := rfl
    rw [hz]
    refine ⟨?_, ?_, ?_⟩
    · rw [hc]; rfl
    · rw [hc]; simp [pBad, wB]
    · intro h'; exact absurd h' (by simp [pBad])
  · intro r hr
    exact (hh r (List.mem_of_getLast? hr)).1.symm


noncomputable def A (ε : ℝ) : Controller X where
  action h := by
    classical
    exact PMF.pure (if AllowedPolicy X ε h pBad then pBad else Classical.choose (allowed_exists ε h))
  endProbability h p o := by
    classical
    exact ⟨if positiveDoubled X h p o then 1 else if zeroAssociated X h p then
      (if h = [] then 0 else 1) else 0, by split_ifs <;> simp⟩

lemma obs_mass (o : Observation X) : observationMass X d pBad o = if o = oStar then 1 else 0 := by
  obtain ⟨c, p, a⟩ := o
  have e1 : c = fun _ => c 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have e2 : p = fun _ => p 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have e3 : a = fun _ _ => a 0 0 := funext fun i => funext fun j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  rw [e1, e2, e3]
  cases c 0 <;> cases p 0 <;> cases a 0 0 <;>
    simp [observationMass, bernoulliMass, oStar, d, pBad, funext_iff, Fin.forall_fin_one]

lemma action_good (ε : ℝ) (h : History X) (hh : Good h) : (A ε).action h = PMF.pure pBad := by
  simp [A, allowed_bad ε h hh]

lemma base_good (h : History X) (hh : Good h) : Good (episodeBase h) := good_take h hh _

lemma zA_good (h : History X) (hh : Good h) : zeroAssociated X h pBad := by
  refine ⟨.ordinary 0 0, ?_, ?_⟩
  · simp [associated, pBad]
  · rw [count_good _ (base_good h hh), opp_zero_ord]; simp

lemma endp_good (ε : ℝ) (h : History X) (hh : Good h) :
    ((A ε).endProbability h pBad oStar).val = if h = [] then 0 else 1 := by
  have hz := zA_good h hh
  simp only [A]
  by_cases h0 : h = []
  · subst h0
    have : ¬ positiveDoubled X [] pBad oStar := by
      rintro ⟨k, _, hk, _⟩
      simp [episodeBase, count] at hk
    simp [this, hz]
  · split_ifs <;> simp_all


def next (j : ℕ) : Record X := ⟨pBad, oStar, decide (j ≠ 0)⟩

def seg (a n : ℕ) : History X := List.ofFn (fun i : Fin n => next (a + i))

lemma seg_succ (a n : ℕ) : seg a (n + 1) = next a :: seg (a + 1) n := by
  simp [seg, List.ofFn_succ]
  funext i; congr 1; omega

lemma seg_zero_snoc (a : ℕ) : seg 0 a ++ [next a] = seg 0 (a + 1) := by
  rw [seg, seg, List.ofFn_succ' (n := a)]; simp

lemma seg_length (a n : ℕ) : (seg a n).length = n := by simp [seg]

lemma seg_good (a n : ℕ) : Good (seg a n) := by
  intro r hr
  simp [seg, List.mem_ofFn] at hr
  obtain ⟨i, rfl⟩ := hr
  exact ⟨rfl, rfl⟩

lemma seg_nil_iff (a : ℕ) : seg 0 a = [] ↔ a = 0 := by
  rw [← List.length_eq_zero_iff, seg_length]

lemma step (ε : ℝ) (a : ℕ) (r : Record X) :
    stepMass X d (A ε) (seg 0 a) r = if r = next a then 1 else 0 := by
  unfold stepMass
  rw [action_good ε _ (seg_good 0 a)]
  obtain ⟨p, o, s⟩ := r
  by_cases hp : p = pBad
  · subst hp
    rw [obs_mass]
    by_cases ho : o = oStar
    · subst ho
      dsimp only
      rw [endp_good ε _ (seg_good 0 a)]; simp only [seg_nil_iff]
      by_cases ha : a = 0 <;> cases s <;> simp [next, ha, bernoulliMass]
    · simp [ho, next]
  · simp [hp, next, PMF.pure_apply]

lemma mass_seg (ε : ℝ) (z : History X) : ∀ a : ℕ,
    extensionMass X d (A ε) (seg 0 a) z = if z = seg a z.length then 1 else 0 := by
  induction z with
  | nil => intro a; simp [extensionMass, seg]
  | cons r rs ih =>
    intro a
    simp only [extensionMass, step, List.length_cons, seg_succ]
    by_cases hr : r = next a
    · subst hr
      rw [seg_zero_snoc, ih (a + 1)]
      simp
    · simp [hr]


lemma expect_seg (ε : ℝ) (a T : ℕ) (f : History X → ℝ) :
    expectFrom X d (A ε) (seg 0 a) T f = f (seg 0 a ++ seg a T) := by
  unfold expectFrom
  rw [Finset.sum_eq_single (fun i : Fin T => next (a + i))]
  · rw [mass_seg]; simp [seg]
  · intro z _ hz
    rw [mass_seg]
    have : ¬ List.ofFn z = seg a T := by
      intro h
      exact hz (List.ofFn_injective h)
    simp [List.length_ofFn, this]
  · simp

lemma nil_eq : ([] : History X) = seg 0 0 := by simp [seg]

lemma pos_mass (ε : ℝ) (h : History X) (hh : 0 < extensionMass X d (A ε) [] h) :
    h = seg 0 h.length := by
  rw [nil_eq, mass_seg] at hh
  by_contra hc; simp [hc] at hh

lemma isAlg (ε : ℝ) : IsAlgorithm X d ε (A ε) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h p hp
    simp only [A, PMF.mem_support_pure_iff] at hp
    subst hp
    split_ifs with h1
    · exact h1
    · exact Classical.choose_spec (allowed_exists ε h)
  · intro h p o _
    refine ⟨fun hpd => by simp [A, hpd], fun hpd hz => by simp [A, hpd, hz]⟩
  · intro h hh
    have he := pos_mass ε h hh
    rw [he]
    apply tendsto_const_nhds.congr'
    rw [EventuallyEq, eventually_atTop]
    refine ⟨2, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
    unfold survival
    rw [expect_seg]
    rw [if_neg]
    rw [seg_length]
    intro hall
    have := hall (next (h.length + 1)) (by
      rw [List.drop_left' (seg_length _ _)]
      rw [show 2 + k = (k + 1) + 1 by omega, seg_succ, seg_succ]
      simp)
    simp [next] at this


lemma bad_true (g : History X) (hg : Good g) : badEvent X d (fun _ _ => true) g := by
  refine ⟨.primary 0 1, ?_⟩
  rw [if_pos (by rw [count_good g hg, opp_zero_prim]; simp)]

lemma bad_false (g : History X) (hg : Good g) : ¬ badEvent X d (fun _ _ => false) g := by
  rintro ⟨k, hk⟩
  split_ifs at hk with h0
  rw [emp_good g hg k h0, sub_self, abs_zero] at hk
  have : 0 ≤ 2 * Real.log (g.length + 1) / count g k := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact mul_nonneg zero_le_two (Real.log_nonneg (by linarith [(Nat.cast_nonneg g.length : (0:ℝ) ≤ _)]))
  linarith

lemma regret_eq (ε : ℝ) (T : ℕ) : regret X d (A ε) T = T * (optimum X d - 1) := by
  unfold regret
  rw [nil_eq, expect_seg]
  simp [seg, List.sum_ofFn, next, rev_eq, pBad]
  ring

lemma eventRegret_eq (ε : ℝ) (T : ℕ) (b : Bool) :
    eventRegret X d (A ε) (fun _ _ => b) b T = T * (optimum X d - 1) := by
  unfold eventRegret
  rw [nil_eq, expect_seg]
  have hs : seg 0 0 ++ seg 0 T = seg 0 T := by simp [seg]
  rw [hs]
  trans ∑ _i : Fin T, (optimum X d - 1)
  · apply Finset.sum_congr rfl
    intro i _
    have hg := base_good _ (good_take _ (seg_good 0 T) i.val)
    have hi : (seg 0 T)[i.val]? = some (next i.val) := by simp [seg]
    rw [hi]
    cases b
    · rw [if_pos (by simpa using bad_false _ hg)]
      simp [next, rev_eq, pBad]
    · rw [if_pos (by simpa using bad_true _ hg)]
      simp [next, rev_eq, pBad]
  · simp; ring


lemma arrival_eq : arrivalFloor X d = 1 := by
  unfold arrivalFloor
  have : {v | ∃ p : Policy X, Feasible X p ∧ v = primaryArrival X d p} = {1} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, _, rfl⟩; simp [primaryArrival, d]
    · rintro rfl; exact ⟨pBad, feas _ (fun _ => rfl), by simp [primaryArrival, d]⟩
  rw [this, csInf_singleton]

lemma price_le : priceScale X ≤ 2 := by
  unfold priceScale
  apply max_le
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨p, rfl⟩; simp
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨p, rfl⟩
    have := p.isLt
    simp only [X_original]
    have : (p.val : ℝ) ≤ 1 := by exact_mod_cast (show p.val ≤ 1 by simp at this; omega)
    linarith

lemma price_nonneg : 0 ≤ priceScale X := by
  unfold priceScale
  apply le_max_of_le_left
  apply Real.sSup_nonneg
  rintro _ ⟨p, rfl⟩; simp

lemma menu_eq : menuScale X = 2 := rfl

lemma sqrt_bounds (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt (2 * ((n : ℝ) ^ 4) * Real.log ((n : ℝ) ^ 4)) ≤ 3 * (n : ℝ) ^ 3 ∧
      Real.sqrt ((n : ℝ) ^ 4) ≤ (n : ℝ) ^ 3 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : Real.log ((n : ℝ) ^ 4) ≤ 4 * n := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < n)
    push_cast; nlinarith
  constructor
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h4 : (0:ℝ) ≤ (n:ℝ)^4 := by positivity
    calc 2 * (n:ℝ)^4 * Real.log ((n:ℝ)^4) ≤ 2 * (n:ℝ)^4 * (4 * n) := by
          apply mul_le_mul_of_nonneg_left hl; positivity
      _ = 8 * (n:ℝ)^5 := by ring
      _ ≤ 9 * (n:ℝ)^6 := by
          have : (n:ℝ)^5 ≤ (n:ℝ)^6 := pow_le_pow_right₀ hn' (by norm_num)
          nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ n) 5]
      _ = (3 * (n:ℝ)^3)^2 := by ring
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have : (n:ℝ)^4 ≤ (n:ℝ)^6 := pow_le_pow_right₀ hn' (by norm_num)
    nlinarith

lemma scale_small (C : ℝ) (hC : 0 < C) (T₀ : ℕ) : ∃ T : ℕ, T₀ ≤ T ∧ 1 ≤ T ∧
    ENNReal.ofReal C * regretScale X d 1 T < ENNReal.ofReal T := by
  set n : ℕ := T₀ + ⌈8 * C⌉₊ + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have hnC : 8 * C < n := by
    have := Nat.le_ceil (8 * C)
    have : (⌈8 * C⌉₊ : ℝ) + 1 ≤ n := by rw [hn]; push_cast; linarith
    linarith
  have hT : n ≤ n ^ 4 := Nat.le_self_pow (by norm_num) n
  refine ⟨n ^ 4, by omega, by omega, ?_⟩
  unfold regretScale
  rw [arrival_eq, if_neg one_ne_zero, ← ENNReal.ofReal_mul hC.le]
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  obtain ⟨b1, b2⟩ := sqrt_bounds n hn1
  simp only [X_N, X_M, menu_eq]
  push_cast
  have hP := price_le
  have hP0 := price_nonneg
  have hs1 : 0 ≤ Real.sqrt (2 * ((n : ℝ) ^ 4) * Real.log ((n : ℝ) ^ 4)) := Real.sqrt_nonneg _
  have hs2 : 0 ≤ Real.sqrt ((n : ℝ) ^ 4) := Real.sqrt_nonneg _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have key : 1 * 1 * priceScale X * (1 / 1 * Real.sqrt (2 * (n : ℝ) ^ 4 * Real.log ((n : ℝ) ^ 4)) +
      1 * Real.sqrt ((n : ℝ) ^ 4)) ≤ 8 * (n:ℝ)^3 := by
    have : priceScale X * (Real.sqrt (2 * (n : ℝ) ^ 4 * Real.log ((n : ℝ) ^ 4)) +
      Real.sqrt ((n : ℝ) ^ 4)) ≤ 2 * (4 * (n:ℝ)^3) := by
      apply mul_le_mul hP (by linarith) (by positivity) (by norm_num)
    linarith
  have h3 : 0 < (n:ℝ)^3 := by positivity
  calc C * (1 * 1 * priceScale X * (1 / 1 * Real.sqrt (2 * (n : ℝ) ^ 4 * Real.log ((n : ℝ) ^ 4)) +
      1 * Real.sqrt ((n : ℝ) ^ 4))) ≤ C * (8 * (n:ℝ)^3) := mul_le_mul_of_nonneg_left key hC.le
    _ < n * (n:ℝ)^3 := by nlinarith
    _ = (n:ℝ)^4 := by ring


lemma opt_sub : 1 ≤ optimum X d - 1 := by linarith [opt_ge]

lemma T_le (T : ℕ) : (T : ℝ) ≤ T * (optimum X d - 1) := by
  have := opt_sub; nlinarith [(Nat.cast_nonneg T : (0:ℝ) ≤ T)]

lemma surv01 (k : ℕ) (hk : k ≤ 1) : survival X d (A 1) [] k = 1 := by
  unfold survival
  rw [nil_eq, expect_seg, if_pos]
  intro r hr
  simp only [seg_length, List.drop_left'] at hr
  interval_cases k
  · simp [seg] at hr
  · simp [seg] at hr; subst hr; simp [next]

end CEx

open SimchiLeviAddOn.Learning

theorem solution : ¬ (∀ (X : Market) (d : Tables X) (hd : IsDemand X d)
    (hX : Operational X) (ε : ℝ) (hε : 0 < ε) (A : Controller X)
    (hA : IsAlgorithm X d ε A) (h : History X)
    (hh : 0 < extensionMass X d A [] h) (hstart : lastStop h = h.length),
    expectedLength X d A h ≤ (h.length + 1 : ℝ≥0∞)) := by
  intro H
  have := H CEx.X CEx.d CEx.hd CEx.hX 1 one_pos (CEx.A 1) (CEx.isAlg 1) []
    (by simp [extensionMass]) (by simp [lastStop])
  have h2 : ∑ k ∈ Finset.range 2, ENNReal.ofReal (survival CEx.X CEx.d (CEx.A 1) [] k) ≤
      expectedLength CEx.X CEx.d (CEx.A 1) [] := ENNReal.sum_le_tsum _
  rw [Finset.sum_range_succ, Finset.sum_range_one, CEx.surv01 0 (by norm_num),
    CEx.surv01 1 le_rfl] at h2
  have h3 := h2.trans this
  simp at h3
  norm_num at h3
