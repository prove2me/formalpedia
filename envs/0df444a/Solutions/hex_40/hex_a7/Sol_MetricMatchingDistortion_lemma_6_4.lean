-- Prove2me | solution 1 for MetricMatchingDistortion.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:50:29.97313+00:00
-- url     : https://prove2.me/submissions/24c62096-e181-48c2-8a13-1e8c6a4a3e76

import Mathlib
import Definitions.hex_84.hex_6f.Def_MetricMatchingDistortion_psAlloc
import Definitions.hex_c1.hex_ba.Def_MetricMatchingDistortion_IsPartialFractionalMatching
import Definitions.hex_73.hex_f6.Def_MetricMatchingDistortion_IsConsistentPseudometric
import Definitions.hex_2f.hex_09.Def_MetricMatchingDistortion_matchingCost

open MetricMatchingDistortion ExAnteExPost.RPS Finset

namespace MMD_PS

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {n : ℕ} [NeZero n]

/-- available items of a state -/
def avail (s : EatState (Fin n) (Fin n)) : Finset (Fin n) := univ.filter fun g => 0 < s.rem g

/-- which item each agent eats, on an available set -/
def eS (pick : PickRule (Fin n) (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) : Fin n → Fin n :=
  fun i => pick i S hS

def kS (pick : PickRule (Fin n) (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) (g : Fin n) : ℕ :=
  (univ.filter fun i => eS pick S hS i = g).card

lemma eS_congr (pick : PickRule (Fin n) (Fin n)) {S S' : Finset (Fin n)} (h : S = S')
    (hS : S.Nonempty) (hS' : S'.Nonempty) : eS pick S hS = eS pick S' hS' := by
  subst h; rfl

lemma kS_congr (pick : PickRule (Fin n) (Fin n)) {S S' : Finset (Fin n)} (h : S = S')
    (hS : S.Nonempty) (hS' : S'.Nonempty) : kS pick S hS = kS pick S' hS' := by
  subst h; rfl

/-- time to the next event -/
noncomputable def Δ (pick : PickRule (Fin n) (Fin n)) (s : EatState (Fin n) (Fin n))
    (h : (avail s).Nonempty) : ℝ :=
  (univ.image (eS pick (avail s) h)).inf' (univ_nonempty.image _)
    fun g => s.rem g / (kS pick (avail s) h g : ℝ)

/-- advancing a state by `δ` along the current eating direction -/
noncomputable def adv (pick : PickRule (Fin n) (Fin n)) (s : EatState (Fin n) (Fin n))
    (h : (avail s).Nonempty) (δ : ℝ) : EatState (Fin n) (Fin n) :=
  ⟨fun g => s.rem g - (kS pick (avail s) h g : ℝ) * δ,
    fun i g => s.X i g + if eS pick (avail s) h i = g then δ else 0, s.τ - δ⟩

lemma mem_avail (s : EatState (Fin n) (Fin n)) (g : Fin n) : g ∈ avail s ↔ 0 < s.rem g := by
  simp [avail]

lemma adv_rem (pick : PickRule (Fin n) (Fin n)) (s : EatState (Fin n) (Fin n))
    (h : (avail s).Nonempty) (δ : ℝ) (g : Fin n) :
    (adv pick s h δ).rem g = s.rem g - (kS pick (avail s) h g : ℝ) * δ := rfl

lemma eatStep_active (pick : PickRule (Fin n) (Fin n)) (s : EatState (Fin n) (Fin n))
    (hτ : 0 < s.τ) (h : (avail s).Nonempty) :
    eatStep pick s = adv pick s h (min s.τ (Δ pick s h)) := by
  unfold eatStep
  exact dif_pos (show 0 < s.τ ∧ (univ.filter fun g => 0 < s.rem g).Nonempty from ⟨hτ, h⟩)

lemma eatStep_inactive (pick : PickRule (Fin n) (Fin n)) (s : EatState (Fin n) (Fin n))
    (h : ¬ (0 < s.τ ∧ (avail s).Nonempty)) : eatStep pick s = s := by
  unfold eatStep
  exact dif_neg h

def GoodPick (pick : PickRule (Fin n) (Fin n)) : Prop := ∀ i S (hS : S.Nonempty), pick i S hS ∈ S

lemma rankPick_good (rk : Ranking n) : GoodPick (rankPick rk) := by
  intro i S hS
  unfold rankPick
  have := Finset.min'_mem (S.image (rk i)) (hS.image _)
  obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 this
  rw [← hbe]; simpa using hb

variable {pick : PickRule (Fin n) (Fin n)}

lemma kS_pos (hp : GoodPick pick) (S : Finset (Fin n)) (hS : S.Nonempty) (g : Fin n)
    (hg : g ∈ univ.image (eS pick S hS)) : 0 < kS pick S hS g := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hg
  unfold kS
  exact Finset.card_pos.2 ⟨i, by simp [hi]⟩

lemma kS_zero (S : Finset (Fin n)) (hS : S.Nonempty) (g : Fin n)
    (hg : g ∉ univ.image (eS pick S hS)) : kS pick S hS g = 0 := by
  unfold kS
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  exact hg (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)

lemma image_sub_avail (hp : GoodPick pick) (S : Finset (Fin n)) (hS : S.Nonempty) :
    univ.image (eS pick S hS) ⊆ S := by
  intro g hg
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hg
  rw [← hi]; exact hp i S hS

lemma Δ_pos (hp : GoodPick pick) (s : EatState (Fin n) (Fin n)) (h : (avail s).Nonempty) :
    0 < Δ pick s h := by
  unfold Δ
  rw [Finset.lt_inf'_iff]
  intro g hg
  have hk := kS_pos hp _ h g hg
  have hr : 0 < s.rem g := by
    have := image_sub_avail hp _ h hg
    simpa [avail] using this
  positivity

lemma Δ_le (s : EatState (Fin n) (Fin n)) (h : (avail s).Nonempty) (g : Fin n)
    (hg : g ∈ univ.image (eS pick (avail s) h)) :
    Δ pick s h ≤ s.rem g / (kS pick (avail s) h g : ℝ) :=
  Finset.inf'_le _ hg

lemma exists_argmin (s : EatState (Fin n) (Fin n)) (h : (avail s).Nonempty) :
    ∃ g ∈ univ.image (eS pick (avail s) h),
      Δ pick s h = s.rem g / (kS pick (avail s) h g : ℝ) :=
  Finset.exists_mem_eq_inf' _ _

/-- new remaining is nonneg on items, if δ ≤ Δ -/
lemma adv_rem_nonneg (hp : GoodPick pick) (s : EatState (Fin n) (Fin n)) (h : (avail s).Nonempty)
    (hrem : ∀ g, 0 ≤ s.rem g) {δ : ℝ} (hδ : δ ≤ Δ pick s h) (g : Fin n) :
    0 ≤ (adv pick s h δ).rem g := by
  simp only [adv]
  by_cases hg : g ∈ univ.image (eS pick (avail s) h)
  · have hk : (0 : ℝ) < kS pick (avail s) h g := by exact_mod_cast kS_pos hp _ h g hg
    have := (hδ.trans (Δ_le s h g hg))
    rw [le_div_iff₀ hk] at this
    linarith
  · rw [kS_zero _ h g hg]; simp [hrem g]

/-- partial advance keeps available set -/
lemma adv_avail_lt (hp : GoodPick pick) (s : EatState (Fin n) (Fin n)) (h : (avail s).Nonempty)
    (hrem : ∀ g, 0 ≤ s.rem g) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < Δ pick s h) :
    avail (adv pick s h δ) = avail s := by
  ext g
  rw [mem_avail, mem_avail, adv_rem]
  by_cases hg : g ∈ univ.image (eS pick (avail s) h)
  · have hk : (0 : ℝ) < kS pick (avail s) h g := by exact_mod_cast kS_pos hp _ h g hg
    have h1 := (lt_of_lt_of_le hδ (Δ_le s h g hg))
    rw [lt_div_iff₀ hk] at h1
    have h2 : 0 < s.rem g := by
      have := image_sub_avail hp _ h hg
      simpa [avail] using this
    have h3 : 0 ≤ (kS pick (avail s) h g : ℝ) * δ := by positivity
    constructor <;> intro _ <;> linarith
  · rw [kS_zero _ h g hg]; simp

/-- full advance shrinks the available set -/
lemma adv_avail_full (hp : GoodPick pick) (s : EatState (Fin n) (Fin n))
    (h : (avail s).Nonempty) : (avail (adv pick s h (Δ pick s h))).card < (avail s).card := by
  apply Finset.card_lt_card
  obtain ⟨g, hg, hgeq⟩ := exists_argmin (pick := pick) s h
  have hk : (0 : ℝ) < kS pick (avail s) h g := by exact_mod_cast kS_pos hp _ h g hg
  have hΔ := Δ_pos hp s h
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨g, image_sub_avail hp _ h hg, ?_⟩
  · intro x hx
    rw [mem_avail, adv_rem] at hx
    rw [mem_avail]
    have : (0 : ℝ) ≤ (kS pick (avail s) h x : ℝ) * Δ pick s h := by positivity
    linarith
  · rw [mem_avail, adv_rem, hgeq, mul_div_cancel₀ _ hk.ne']
    simp

/-- the run -/
noncomputable def run (pick : PickRule (Fin n) (Fin n)) (N : ℕ) (s : EatState (Fin n) (Fin n)) :
    EatState (Fin n) (Fin n) := (eatStep pick)^[N] s

def Term (s : EatState (Fin n) (Fin n)) : Prop := ¬ (0 < s.τ ∧ (avail s).Nonempty)

lemma run_term (s : EatState (Fin n) (Fin n)) (hs : Term s) (N : ℕ) : run pick N s = s := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold run at *
    rw [Function.iterate_succ_apply', ih, eatStep_inactive pick s hs]

lemma run_succ (N : ℕ) (s : EatState (Fin n) (Fin n)) :
    run pick (N + 1) s = run pick N (eatStep pick s) := by
  unfold run; rw [Function.iterate_succ_apply]

lemma run_add (N M : ℕ) (s : EatState (Fin n) (Fin n)) :
    run pick (N + M) s = run pick N (run pick M s) := by
  unfold run; rw [Function.iterate_add_apply]

/-- stabilization: after `#avail + 1` steps the state is terminal -/
lemma term_after (hp : GoodPick pick) : ∀ (c : ℕ) (s : EatState (Fin n) (Fin n)),
    (avail s).card ≤ c → ∀ N, c + 1 ≤ N → Term (run pick N s) := by
  intro c
  induction c with
  | zero =>
    intro s hs N hN
    have he : avail s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
    have ht : Term s := by
      intro ⟨_, h⟩; rw [he] at h; exact Finset.not_nonempty_empty h
    rw [run_term s ht]; exact ht
  | succ c ih =>
    intro s hs N hN
    by_cases ht : Term s
    · rw [run_term s ht]; exact ht
    · have ht' : 0 < s.τ ∧ (avail s).Nonempty := not_not.1 ht
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [run_succ, eatStep_active pick s ht'.1 ht'.2]
      rcases le_or_gt s.τ (Δ pick s ht'.2) with hle | hlt
      · rw [min_eq_left hle]
        have hT : Term (adv pick s ht'.2 s.τ) := by
          intro ⟨h1, _⟩; simp [adv] at h1
        rw [run_term _ hT]; exact hT
      · rw [min_eq_right hlt.le]
        exact ih _ (by have := adv_avail_full hp s ht'.2; omega) N' (by omega)

lemma card_avail_le (s : EatState (Fin n) (Fin n)) : (avail s).card ≤ n := by
  calc (avail s).card ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

lemma term_fin (hp : GoodPick pick) (s : EatState (Fin n) (Fin n)) : Term (run pick (n + 1) s) :=
  term_after hp n s (card_avail_le s) (n + 1) le_rfl

lemma run_stable (hp : GoodPick pick) (s : EatState (Fin n) (Fin n)) (c : ℕ)
    (hc : (avail s).card ≤ c) (N M : ℕ) (hN : c + 1 ≤ N) (hM : N ≤ M) :
    run pick M s = run pick N s := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + N := ⟨M - N, by omega⟩
  rw [run_add, run_term _ (term_after hp c s hc N hN)]

/-! ## Invariants -/

def Inv (c : ℝ) (s : EatState (Fin n) (Fin n)) : Prop :=
  (∀ g, s.rem g = 1 - ∑ i, s.X i g) ∧ (∀ i, ∑ g, s.X i g = c - s.τ) ∧ (∀ i g, 0 ≤ s.X i g) ∧
    (∀ g, 0 ≤ s.rem g) ∧ 0 ≤ s.τ

lemma sum_ite_e (S : Finset (Fin n)) (hS : S.Nonempty) (g : Fin n) (δ : ℝ) :
    ∑ i, (if eS pick S hS i = g then δ else 0) = (kS pick S hS g : ℝ) * δ := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma inv_step (hp : GoodPick pick) {c : ℝ} (s : EatState (Fin n) (Fin n)) (hs : Inv c s) :
    Inv c (eatStep pick s) := by
  by_cases ht : Term s
  · rw [eatStep_inactive pick s ht]; exact hs
  have ht' : 0 < s.τ ∧ (avail s).Nonempty := not_not.1 ht
  rw [eatStep_active pick s ht'.1 ht'.2]
  have hΔ := Δ_pos hp s ht'.2
  set δ := min s.τ (Δ pick s ht'.2) with hδ
  have hδ0 : 0 ≤ δ := le_min ht'.1.le hΔ.le
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  refine ⟨fun g => ?_, fun i => ?_, fun i g => ?_, fun g => ?_, ?_⟩
  · simp only [adv]
    rw [Finset.sum_add_distrib, sum_ite_e, h1 g]; ring
  · simp only [adv]
    rw [Finset.sum_add_distrib, h2 i, Finset.sum_ite_eq]
    simp; ring
  · simp only [adv]
    have := h3 i g
    split_ifs <;> linarith
  · exact adv_rem_nonneg hp s ht'.2 h4 (min_le_right _ _) g
  · simp only [adv]; linarith [min_le_left s.τ (Δ pick s ht'.2)]

lemma inv_run (hp : GoodPick pick) {c : ℝ} (N : ℕ) (s : EatState (Fin n) (Fin n)) (hs : Inv c s) :
    Inv c (run pick N s) := by
  induction N generalizing s with
  | zero => exact hs
  | succ N ih => rw [run_succ]; exact ih _ (inv_step hp s hs)

/-- a terminal state with the invariant and `c ≤ 1` has used all its time -/
lemma term_tau {c : ℝ} (hc : c ≤ 1) (s : EatState (Fin n) (Fin n)) (hs : Inv c s) (ht : Term s) :
    s.τ = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  by_contra hne
  have hpos : 0 < s.τ := lt_of_le_of_ne h5 (Ne.symm hne)
  have hemp : ¬ (avail s).Nonempty := fun h => ht ⟨hpos, h⟩
  have hz : ∀ g, s.rem g = 0 := by
    intro g
    by_contra hg
    exact hemp ⟨g, by simp [avail]; exact lt_of_le_of_ne (h4 g) (Ne.symm hg)⟩
  have hsum : ∑ g, ∑ i, s.X i g = n := by
    have : ∀ g, ∑ i, s.X i g = 1 := fun g => by linarith [h1 g, hz g]
    simp [this]
  rw [Finset.sum_comm] at hsum
  simp_rw [h2] at hsum
  simp at hsum
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have : c - s.τ = 1 := by
    have := hsum; field_simp at this; nlinarith
  linarith

/-! ## psAlloc -/

def start (t : ℝ) : EatState (Fin n) (Fin n) := ⟨fun _ => 1, fun _ _ => 0, t⟩

lemma inv_start (t : ℝ) (ht : 0 ≤ t) : Inv t (start (n := n) t) := by
  refine ⟨fun g => by simp [start], fun i => by simp [start], fun i g => by simp [start],
    fun g => by simp [start], ht⟩

/-- the final state at time t -/
noncomputable def St (rk : Ranking n) (t : ℝ) : EatState (Fin n) (Fin n) :=
  run (rankPick rk) (n + 1) (start t)

lemma psAlloc_eq (rk : Ranking n) (t : ℝ) : psAlloc rk t = (St rk t).X := rfl

lemma St_inv (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) : Inv t (St rk t) :=
  inv_run (rankPick_good rk) _ _ (inv_start t ht0)

lemma St_tau (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (St rk t).τ = 0 :=
  term_tau ht1 _ (St_inv rk t ht0) (term_fin (rankPick_good rk) _)

lemma remaining_eq (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (b : Fin n) :
    remaining rk t b = (St rk t).rem b := by
  unfold remaining; rw [psAlloc_eq, (St_inv rk t ht0).1 b]

lemma ps_rows (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a : Fin n) :
    ∑ b, psAlloc rk t a b = t := by
  rw [psAlloc_eq, (St_inv rk t ht0).2.1 a, St_tau rk t ht0 ht1]; ring

lemma ps_partial (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsPartialFractionalMatching (psAlloc rk t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := St_inv rk t ht0
  refine ⟨h3, fun a => by rw [ps_rows rk t ht0 ht1]; exact ht1, fun b => ?_⟩
  rw [psAlloc_eq]; linarith [h1 b, h4 b]

lemma ps_remaining_sum (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ b, remaining rk t b = n * (1 - t) := by
  unfold remaining
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp_rw [ps_rows rk t ht0 ht1]
  simp; ring

theorem ps_mass_thm (rk : Ranking n) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsPartialFractionalMatching (psAlloc rk t) ∧ (∀ a, ∑ b, psAlloc rk t a b = t) ∧
        ∑ b, remaining rk t b = n * (1 - t)) ∧
      ∀ k : ℝ, 0 < k → k ≤ n → unmatchedMass (psAlloc rk (1 - k / n)) = k := by
  refine ⟨fun t ht0 ht1 => ⟨ps_partial rk t ht0 ht1, ps_rows rk t ht0 ht1,
    ps_remaining_sum rk t ht0 ht1⟩, fun k hk0 hkn => ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : k / n ≤ 1 := (div_le_one hn).2 hkn
  have h0 : 0 < k / n := div_pos hk0 hn
  unfold unmatchedMass
  have hr : ∀ a, ∑ b, psAlloc rk (1 - k / n) a b = 1 - k / n :=
    ps_rows rk _ (by linarith) (by linarith)
  rw [Finset.sum_congr rfl fun a _ => hr a]
  simp
  field_simp

/-! ## Concatenation -/

def withTau (s : EatState (Fin n) (Fin n)) (τ : ℝ) : EatState (Fin n) (Fin n) := ⟨s.rem, s.X, τ⟩

lemma state_eq {s s' : EatState (Fin n) (Fin n)} (h1 : s.rem = s'.rem) (h2 : s.X = s'.X)
    (h3 : s.τ = s'.τ) : s = s' := by
  cases s; cases s'; simp_all

lemma Δ_adv (hp : GoodPick pick) (s : EatState (Fin n) (Fin n)) (h : (avail s).Nonempty)
    (hrem : ∀ g, 0 ≤ s.rem g) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < Δ pick s h)
    (h' : (avail (adv pick s h δ)).Nonempty) :
    Δ pick (adv pick s h δ) h' = Δ pick s h - δ := by
  have hav := adv_avail_lt hp s h hrem hδ0 hδ
  have he : eS pick (avail (adv pick s h δ)) h' = eS pick (avail s) h := eS_congr pick hav _ _
  have hk : kS pick (avail (adv pick s h δ)) h' = kS pick (avail s) h := kS_congr pick hav _ _
  have h1 : Δ pick (adv pick s h δ) h' = (univ.image (eS pick (avail s) h)).inf'
      (univ_nonempty.image _) (fun g => s.rem g / (kS pick (avail s) h g : ℝ) - δ) := by
    unfold Δ
    apply Finset.inf'_congr
    · rw [he]
    · intro g hg
      rw [he] at hg
      rw [hk, adv_rem]
      have hkp : (0 : ℝ) < kS pick (avail s) h g := by exact_mod_cast kS_pos hp _ h g hg
      field_simp
  rw [h1]
  apply le_antisymm
  · obtain ⟨g, hg, hgeq⟩ := exists_argmin (pick := pick) s h
    rw [hgeq]
    exact Finset.inf'_le (fun g => s.rem g / (kS pick (avail s) h g : ℝ) - δ) hg
  · apply Finset.le_inf'
    intro g hg
    have := Δ_le (pick := pick) s h g hg
    linarith

lemma avail_withTau (s : EatState (Fin n) (Fin n)) (τ : ℝ) : avail (withTau s τ) = avail s := rfl

lemma term_withTau_zero (s : EatState (Fin n) (Fin n)) : Term (withTau s 0) := by
  intro ⟨h, _⟩; simp [withTau] at h

lemma concat (hp : GoodPick pick) : ∀ (c : ℕ) (s : EatState (Fin n) (Fin n)),
    (avail s).card ≤ c → (∀ g, 0 ≤ s.rem g) → ∀ h₁ h₂ : ℝ, 0 ≤ h₁ → 0 ≤ h₂ →
    (run pick (n + 1) (withTau s (h₁ + h₂))).rem =
        (run pick (n + 1) (withTau (run pick (n + 1) (withTau s h₁)) h₂)).rem ∧
      (run pick (n + 1) (withTau s (h₁ + h₂))).X =
        (run pick (n + 1) (withTau (run pick (n + 1) (withTau s h₁)) h₂)).X := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro s hc hrem h₁ h₂ hh₁ hh₂
  by_cases ha : (avail s).Nonempty
  swap
  · have hT : ∀ τ, Term (withTau s τ) := fun τ ⟨_, h⟩ => ha h
    rw [run_term _ (hT _), run_term _ (hT _)]
    have hT2 : Term (withTau (withTau s h₁) h₂) := fun ⟨_, h⟩ => ha h
    rw [run_term _ hT2]
    exact ⟨rfl, rfl⟩
  rcases hh₁.lt_or_eq with hpos | hzero
  swap
  · subst hzero
    rw [run_term _ (term_withTau_zero s), zero_add]
    exact ⟨rfl, rfl⟩
  have hΔ := Δ_pos hp s ha
  rcases lt_or_ge h₁ (Δ pick s ha) with hlt | hge
  · -- partial first step
    have hstep1 : eatStep pick (withTau s h₁) = adv pick (withTau s h₁) ha h₁ := by
      rw [eatStep_active pick (withTau s h₁) hpos ha]
      congr 1
      exact min_eq_left hlt.le
    set s1 := adv pick (withTau s h₁) ha h₁ with hs1
    have hT1 : Term s1 := by intro ⟨h, _⟩; simp [hs1, adv, withTau] at h
    have hrun1 : run pick (n + 1) (withTau s h₁) = s1 := by
      rw [run_succ, hstep1, run_term _ hT1]
    rw [hrun1]
    rcases hh₂.lt_or_eq with hpos2 | hzero2
    swap
    · subst hzero2
      rw [add_zero, run_succ, hstep1, run_term _ hT1, run_term _ (term_withTau_zero s1)]
      exact ⟨rfl, rfl⟩
    have hav1 : avail s1 = avail s :=
      adv_avail_lt (s := withTau s h₁) hp ha hrem hh₁ hlt
    have ha1 : (avail (withTau s1 h₂)).Nonempty := by rw [avail_withTau, hav1]; exact ha
    have hΔ1 : Δ pick (withTau s1 h₂) ha1 = Δ pick s ha - h₁ :=
      Δ_adv (s := withTau s h₁) hp ha hrem hh₁ hlt ha1
    have hpos12 : 0 < h₁ + h₂ := by linarith
    rw [run_succ, run_succ, eatStep_active pick (withTau s (h₁ + h₂)) hpos12 ha,
      eatStep_active pick (withTau s1 h₂) hpos2 ha1, hΔ1]
    have he : eS pick (avail (withTau s1 h₂)) ha1 = eS pick (avail s) ha :=
      eS_congr pick (by rw [avail_withTau, hav1]) _ _
    have hk : kS pick (avail (withTau s1 h₂)) ha1 = kS pick (avail s) ha :=
      kS_congr pick (by rw [avail_withTau, hav1]) _ _
    have hmin : min (h₁ + h₂) (Δ pick s ha) = h₁ + min h₂ (Δ pick s ha - h₁) := by
      rw [← min_add_add_left]; congr 1; ring
    have : adv pick (withTau s (h₁ + h₂)) ha (min (h₁ + h₂) (Δ pick s ha)) =
        adv pick (withTau s1 h₂) ha1 (min h₂ (Δ pick s ha - h₁)) := by
      apply state_eq
      · funext g
        change s.rem g - (kS pick (avail s) ha g : ℝ) * min (h₁ + h₂) (Δ pick s ha) =
          (s.rem g - (kS pick (avail s) ha g : ℝ) * h₁) -
            (kS pick (avail (withTau s1 h₂)) ha1 g : ℝ) * min h₂ (Δ pick s ha - h₁)
        rw [hk, hmin]
        ring
      · funext i g
        change s.X i g + (if eS pick (avail s) ha i = g then min (h₁ + h₂) (Δ pick s ha) else 0) =
          (s.X i g + if eS pick (avail s) ha i = g then h₁ else 0) +
            (if eS pick (avail (withTau s1 h₂)) ha1 i = g then min h₂ (Δ pick s ha - h₁) else 0)
        rw [he, hmin]
        split_ifs <;> ring
      · change h₁ + h₂ - min (h₁ + h₂) (Δ pick s ha) = h₂ - min h₂ (Δ pick s ha - h₁)
        rw [hmin]; ring
    exact ⟨congrArg (fun x => (run pick n x).rem) this, congrArg (fun x => (run pick n x).X) this⟩
  · -- full first step
    have hm : ∀ τ, Δ pick s ha ≤ τ → eatStep pick (withTau s τ) =
        withTau (adv pick s ha (Δ pick s ha)) (τ - Δ pick s ha) := by
      intro τ hτ
      rw [eatStep_active pick (withTau s τ) (lt_of_lt_of_le hΔ hτ) ha]
      have : min (withTau s τ).τ (Δ pick (withTau s τ) ha) = Δ pick s ha := min_eq_right hτ
      rw [this]
      rfl
    set s' := adv pick s ha (Δ pick s ha) with hs'
    have hcard : (avail s').card < (avail s).card := adv_avail_full hp s ha
    have hrem' : ∀ g, 0 ≤ s'.rem g := adv_rem_nonneg hp s ha hrem le_rfl
    have hstab : ∀ τ, run pick n (withTau s' τ) = run pick (n + 1) (withTau s' τ) := by
      intro τ
      exact (run_stable hp (withTau s' τ) (avail s').card le_rfl n (n + 1)
        (by have := card_avail_le s; omega) (by omega)).symm
    rw [run_succ n (withTau s (h₁ + h₂)), run_succ n (withTau s h₁), hm _ (by linarith), hm _ hge,
      hstab, hstab]
    have := ih (avail s').card (by omega) s' le_rfl hrem' (h₁ - Δ pick s ha) h₂ (by linarith) hh₂
    rw [show h₁ + h₂ - Δ pick s ha = h₁ - Δ pick s ha + h₂ by ring]
    exact this

/-- the time-`t+h` allocation is obtained by running from the time-`t` state with budget `h` -/
lemma psAlloc_add (rk : Ranking n) (t h : ℝ) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    psAlloc rk (t + h) = (run (rankPick rk) (n + 1) (withTau (St rk t) h)).X := by
  have := (concat (rankPick_good rk) n (start t) (card_avail_le _) (fun g => by simp [start])
    t h ht hh).2
  exact this

lemma X_mono_step (hp : GoodPick pick) (s : EatState (Fin n) (Fin n)) (i g : Fin n) :
    s.X i g ≤ (eatStep pick s).X i g := by
  by_cases ht : Term s
  · rw [eatStep_inactive pick s ht]
  have ht' : 0 < s.τ ∧ (avail s).Nonempty := not_not.1 ht
  rw [eatStep_active pick s ht'.1 ht'.2]
  have h0 : 0 ≤ min s.τ (Δ pick s ht'.2) := le_min ht'.1.le (Δ_pos hp s ht'.2).le
  simp only [adv]
  split_ifs <;> linarith

lemma X_mono_run (hp : GoodPick pick) (N : ℕ) (s : EatState (Fin n) (Fin n)) (i g : Fin n) :
    s.X i g ≤ (run pick N s).X i g := by
  induction N generalizing s with
  | zero => exact le_rfl
  | succ N ih => rw [run_succ]; exact (X_mono_step hp s i g).trans (ih _)

lemma psAlloc_mono (rk : Ranking n) (t s : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) (a b : Fin n) :
    psAlloc rk t a b ≤ psAlloc rk s a b := by
  have := psAlloc_add rk t (s - t) ht (by linarith)
  rw [add_sub_cancel] at this
  rw [this, psAlloc_eq]
  exact X_mono_run (rankPick_good rk) (n + 1) (withTau (St rk t) (s - t)) a b

lemma psAlloc_lip (rk : Ranking n) (t s : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1)
    (a b : Fin n) : psAlloc rk s a b - psAlloc rk t a b ≤ s - t := by
  have h1 := ps_rows rk s (by linarith) hs a
  have h2 := ps_rows rk t ht (by linarith) a
  have : psAlloc rk s a b - psAlloc rk t a b ≤ ∑ b', (psAlloc rk s a b' - psAlloc rk t a b') :=
    Finset.single_le_sum (f := fun b' => psAlloc rk s a b' - psAlloc rk t a b')
      (fun b' _ => by linarith [psAlloc_mono rk t s ht hts a b']) (Finset.mem_univ b)
  rw [Finset.sum_sub_distrib, h1, h2] at this
  exact this

lemma fracCost_lip (rk : Ranking n) (d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ)
    (hd : ∀ a b, 0 ≤ d (Sum.inl a) (Sum.inr b)) (t s : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1) :
    0 ≤ fracCost (psAlloc rk s) d - fracCost (psAlloc rk t) d ∧
    fracCost (psAlloc rk s) d - fracCost (psAlloc rk t) d ≤
      (s - t) * ∑ a, ∑ b, d (Sum.inl a) (Sum.inr b) := by
  unfold fracCost
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← sub_mul]
  constructor
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (by linarith [psAlloc_mono rk t s ht hts a b]) (hd a b)
  · exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (psAlloc_lip rk t s ht hts hs a b) (hd a b)

lemma fracCost_cont (rk : Ranking n) (d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ)
    (hd : ∀ a b, 0 ≤ d (Sum.inl a) (Sum.inr b)) :
    ContinuousOn (fun s => fracCost (psAlloc rk s) d) (Set.Icc 0 1) := by
  set K := ∑ a, ∑ b, d (Sum.inl a) (Sum.inr b)
  have hK : 0 ≤ K := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hd a b
  have hL : LipschitzOnWith (Real.toNNReal K) (fun s => fracCost (psAlloc rk s) d) (Set.Icc 0 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
    rcases le_total x y with hxy | hxy
    · have := fracCost_lip rk d hd x y hx.1 hxy hy.2
      rw [abs_sub_comm, abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have := fracCost_lip rk d hd y x hy.1 hxy hx.2
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      linarith
  exact hL.continuousOn

/-! ## Local linearity -/

lemma avail_St (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) :
    avail (St rk t) = univ.filter fun b => 0 < remaining rk t b := by
  ext b; rw [mem_avail]; simp [remaining_eq rk t ht0]

lemma avail_St_nonempty (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (avail (St rk t)).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hz : ∀ b, remaining rk t b ≤ 0 := by
    intro b
    by_contra hb
    have : b ∈ avail (St rk t) := by rw [avail_St rk t ht0]; simp; linarith
    rw [h] at this; simp at this
  have hs := ps_remaining_sum rk t ht0 ht1.le
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have : ∑ b, remaining rk t b ≤ 0 := Finset.sum_nonpos fun b _ => hz b
  nlinarith

lemma eS_St (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (a : Fin n) :
    eS (rankPick rk) (avail (St rk t)) (avail_St_nonempty rk t ht0 ht1) a = eatenItem rk t a := by
  have hne : (univ.filter fun b => 0 < remaining rk t b).Nonempty := by
    rw [← avail_St rk t ht0]; exact avail_St_nonempty rk t ht0 ht1
  unfold eatenItem
  rw [dif_pos hne]
  exact congrFun (eS_congr (rankPick rk) (avail_St rk t ht0) _ hne) a

/-- the gap until the next event after time `t` -/
noncomputable def gap (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : ℝ :=
  Δ (rankPick rk) (St rk t) (avail_St_nonempty rk t ht0 ht1)

lemma gap_pos (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : 0 < gap rk t ht0 ht1 :=
  Δ_pos (rankPick_good rk) _ _

lemma psAlloc_local (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (h : ℝ) (hh : 0 ≤ h)
    (hlt : h < gap rk t ht0 ht1) (a b : Fin n) :
    psAlloc rk (t + h) a b = psAlloc rk t a b + if eatenItem rk t a = b then h else 0 := by
  rw [psAlloc_add rk t h ht0 hh]
  rcases hh.lt_or_eq with hpos | hzero
  · have ha := avail_St_nonempty rk t ht0 ht1
    rw [run_succ, eatStep_active _ _ hpos (by rw [avail_withTau]; exact ha)]
    have hmin : min (withTau (St rk t) h).τ (Δ (rankPick rk) (withTau (St rk t) h)
        (by rw [avail_withTau]; exact ha)) = h := min_eq_left hlt.le
    rw [hmin]
    have hT : Term (adv (rankPick rk) (withTau (St rk t) h) (by rw [avail_withTau]; exact ha) h) := by
      intro ⟨h1, _⟩; simp [adv, withTau] at h1
    rw [run_term _ hT]
    simp only [adv, withTau]
    rw [← eS_St rk t ht0 ht1 a]
    rfl
  · subst hzero
    rw [run_term _ (term_withTau_zero _)]
    simp [withTau, psAlloc_eq]

lemma fracCost_add_dir (X : Fin n → Fin n → ℝ) (e : Fin n → Fin n) (h : ℝ)
    (d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) :
    fracCost (fun a b => X a b + if e a = b then h else 0) d =
      fracCost X d + h * ∑ a, d (Sum.inl a) (Sum.inr (e a)) := by
  unfold fracCost
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.mul_sum]

lemma hasDerivWithin_cost (rk : Ranking n) (d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivWithinAt (fun s => fracCost (psAlloc rk s) d)
      (∑ a, d (Sum.inl a) (Sum.inr (eatenItem rk t a))) (Set.Ici t) t := by
  set R := ∑ a, d (Sum.inl a) (Sum.inr (eatenItem rk t a))
  have hg : HasDerivWithinAt (fun s => fracCost (psAlloc rk t) d + (s - t) * R) R (Set.Ici t) t := by
    have := ((hasDerivAt_id' t).sub_const t).mul_const R
    simp only [one_mul] at this
    exact (this.const_add _).hasDerivWithinAt
  apply hg.congr_of_eventuallyEq
  · have hmem : Set.Ici t ∩ Set.Iio (t + gap rk t ht0 ht1) ∈ nhdsWithin t (Set.Ici t) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith [gap_pos rk t ht0 ht1]))
    filter_upwards [hmem] with s hs
    obtain ⟨hs1, hs2⟩ := hs
    have hloc := fun a b => psAlloc_local rk t ht0 ht1 (s - t) (by simp at hs1; linarith)
      (by simp at hs2; linarith) a b
    have hfun : psAlloc rk s = fun a b => psAlloc rk t a b + if eatenItem rk t a = b then s - t else 0 := by
      funext a b; rw [← hloc a b]; congr 1; ring
    rw [hfun, fracCost_add_dir]
  · simp

/-! ## Rate inequality -/

lemma rate_ineq (rk : Ranking n) (d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ)
    (hd : IsConsistentPseudometric rk d) (πstar : Equiv.Perm (Fin n)) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    (1 - t) * ∑ a, d (Sum.inl a) (Sum.inr (eatenItem rk t a)) ≤
      matchingCost πstar d + fracCost (psAlloc rk t) d := by
  obtain ⟨⟨hnn, hdiag, hsymm, htri⟩, hcons⟩ := hd
  set A := univ.filter fun b => 0 < remaining rk t b with hAdef
  have hA : A.Nonempty := by rw [hAdef, ← avail_St rk t ht0]; exact avail_St_nonempty rk t ht0 ht1
  set g : Fin n ⊕ Fin n → ℝ := fun v => A.inf' hA fun b => d v (Sum.inr b) with hgdef
  have hg_le : ∀ v b, b ∈ A → g v ≤ d v (Sum.inr b) := fun v b hb =>
    Finset.inf'_le (fun b => d v (Sum.inr b)) hb
  have hg_nn : ∀ v, 0 ≤ g v := fun v => Finset.le_inf' _ _ fun b _ => hnn _ _
  have hg_lip : ∀ u v, g u ≤ d u v + g v := by
    intro u v
    obtain ⟨b, hb, hgb⟩ := Finset.exists_mem_eq_inf' hA (fun b => d v (Sum.inr b))
    have : g v = d v (Sum.inr b) := hgb
    linarith [hg_le u b hb, htri u (Sum.inr b) v]
  have hg_item : ∀ b ∈ A, g (Sum.inr b) = 0 := fun b hb =>
    le_antisymm (by have := hg_le (Sum.inr b) b hb; rwa [hdiag] at this) (hg_nn _)
  have hg_agent : ∀ a, g (Sum.inl a) = d (Sum.inl a) (Sum.inr (eatenItem rk t a)) := by
    intro a
    have he : eatenItem rk t a = rankPick rk a A hA := by unfold eatenItem; rw [dif_pos hA]
    rw [he]
    set e := rankPick rk a A hA
    have heA : e ∈ A := rankPick_good rk a A hA
    apply le_antisymm (hg_le _ e heA)
    apply Finset.le_inf'
    intro b hb
    by_cases hbe : b = e
    · rw [hbe]
    · apply hcons
      unfold Prefers
      have h1 : rk a e = (A.image (rk a)).min' (hA.image _) := by
        simp [e, rankPick]
      have h2 : rk a e ≤ rk a b := by rw [h1]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hb)
      exact lt_of_le_of_ne h2 (fun h => hbe ((rk a).injective h).symm)
  -- column/row data
  have hrows := ps_rows rk t ht0 ht1.le
  have hq : ∀ b, ∑ a, psAlloc rk t a b = 1 - remaining rk t b := fun b => by unfold remaining; ring
  have hqnn : ∀ b, 0 ≤ remaining rk t b := fun b => by
    have := (ps_partial rk t ht0 ht1.le).2.2 b; unfold remaining; linarith
  have hgq : ∀ b, g (Sum.inr b) * remaining rk t b = 0 := by
    intro b
    by_cases hb : b ∈ A
    · rw [hg_item b hb, zero_mul]
    · have : remaining rk t b = 0 := by
        simp [hAdef] at hb; linarith [hqnn b]
      rw [this, mul_zero]
  have hX0 := (ps_partial rk t ht0 ht1.le).1
  -- lower bound
  have hlow : ∑ a, (g (Sum.inl a) - g (Sum.inr (πstar a))) +
      ∑ a, ∑ b, psAlloc rk t a b * (g (Sum.inr b) - g (Sum.inl a)) ≤
      matchingCost πstar d + fracCost (psAlloc rk t) d := by
    unfold matchingCost fracCost
    apply add_le_add
    · exact Finset.sum_le_sum fun a _ => by linarith [hg_lip (Sum.inl a) (Sum.inr (πstar a))]
    · refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      apply mul_le_mul_of_nonneg_left _ (hX0 a b)
      have := hg_lip (Sum.inr b) (Sum.inl a)
      rw [hsymm] at this; linarith
  have hS1 : ∑ a, ∑ b, psAlloc rk t a b * g (Sum.inr b) = ∑ b, g (Sum.inr b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, hq b]
    linarith [hgq b]
  have hS2 : ∑ a, ∑ b, psAlloc rk t a b * g (Sum.inl a) = ∑ a, g (Sum.inl a) * t := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, hrows a, mul_comm]
  have hperm : ∑ a, g (Sum.inr (πstar a)) = ∑ b, g (Sum.inr b) :=
    Equiv.sum_comp πstar (fun b => g (Sum.inr b))
  have hid : ∑ a, (g (Sum.inl a) - g (Sum.inr (πstar a))) +
      ∑ a, ∑ b, psAlloc rk t a b * (g (Sum.inr b) - g (Sum.inl a)) =
      (1 - t) * ∑ a, g (Sum.inl a) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hS1, hS2, hperm, Finset.mul_sum]
    have : ∀ a, (1 - t) * g (Sum.inl a) = g (Sum.inl a) - g (Sum.inl a) * t := fun a => by ring
    simp_rw [this, Finset.sum_sub_distrib]
    ring
  have hfin : ∑ a, d (Sum.inl a) (Sum.inr (eatenItem rk t a)) = ∑ a, g (Sum.inl a) :=
    Finset.sum_congr rfl fun a _ => (hg_agent a).symm
  rw [hfin, ← hid]
  exact hlow

theorem lemma_6_4_thm (rk : Ranking n) (d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ)
    (hd : IsConsistentPseudometric rk d) (πstar : Equiv.Perm (Fin n)) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    HasDerivWithinAt (fun s => fracCost (psAlloc rk s) d)
        (∑ a, d (Sum.inl a) (Sum.inr (eatenItem rk t a))) (Set.Ici t) t ∧
      ∑ a, d (Sum.inl a) (Sum.inr (eatenItem rk t a)) ≤
        (matchingCost πstar d + fracCost (psAlloc rk t) d) / (1 - t) := by
  refine ⟨hasDerivWithin_cost rk d t ht0 ht1, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  linarith [rate_ineq rk d hd πstar t ht0 ht1]

lemma fracCost_zero (rk : Ranking n) (d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) :
    fracCost (psAlloc rk 0) d = 0 := by
  have h0 : ∀ a b, psAlloc rk 0 a b = 0 := by
    intro a b
    have hX0 := (ps_partial rk 0 le_rfl zero_le_one).1
    have := Finset.single_le_sum (f := fun b => psAlloc rk 0 a b) (fun b _ => hX0 a b)
      (Finset.mem_univ b)
    rw [ps_rows rk 0 le_rfl zero_le_one a] at this
    linarith [hX0 a b]
  unfold fracCost
  simp [h0]

theorem corollary_6_6_thm (rk : Ranking n) (d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ)
    (hd : IsConsistentPseudometric rk d) (πstar : Equiv.Perm (Fin n)) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    fracCost (psAlloc rk t) d ≤ t / (1 - t) * matchingCost πstar d ∧
      ∑ a, d (Sum.inl a) (Sum.inr (eatenItem rk t a)) ≤ matchingCost πstar d / (1 - t) ^ 2 := by
  set O := matchingCost πstar d with hO
  set f : ℝ → ℝ := fun s => fracCost (psAlloc rk s) d with hf
  set R : ℝ → ℝ := fun s => ∑ a, d (Sum.inl a) (Sum.inr (eatenItem rk s a)) with hR
  have hdnn : ∀ a b, 0 ≤ d (Sum.inl a) (Sum.inr b) := fun a b => hd.1.1 _ _
  have hfc : ContinuousOn f (Set.Icc 0 1) := fracCost_cont rk d hdnn
  have hG := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (f := fun s => (1 - s) * (f s + O)) (f' := fun x => (-1) * (f x + O) + (1 - x) * R x)
    (B := fun _ => O) (B' := fun _ => 0)
    (((continuous_const.sub continuous_id).continuousOn).mul
      ((hfc.mono (Set.Icc_subset_Icc le_rfl ht1.le)).add continuousOn_const))
    (fun x hx => by
      have h1 : HasDerivWithinAt (fun s : ℝ => 1 - s) (-1) (Set.Ici x) x :=
        ((hasDerivAt_id' x).const_sub 1).hasDerivWithinAt
      have h2 : HasDerivWithinAt (fun s => f s + O) (R x) (Set.Ici x) x :=
        (hasDerivWithin_cost rk d x hx.1 (by linarith [hx.2])).add_const O
      exact h1.mul h2)
    (by simp [hf, fracCost_zero])
    continuousOn_const
    (fun x _ => hasDerivWithinAt_const _ _ _)
    (fun x hx => by
      have := rate_ineq rk d hd πstar x hx.1 (by linarith [hx.2])
      simp only [hf, hR]
      linarith)
    (Set.right_mem_Icc.2 ht0)
  have h1t : 0 < 1 - t := by linarith
  have hrate := rate_ineq rk d hd πstar t ht0 ht1
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ h1t]
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    have : (1 - t) ^ 2 * R t ≤ (1 - t) * (O + f t) := by
      rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left hrate h1t.le
    simp only [hR, hf] at this hG
    nlinarith

end

end MMD_PS

open MetricMatchingDistortion in
theorem solution (n : ℕ) [NeZero n] (rk : Ranking n) (d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ)
    (hd : IsConsistentPseudometric rk d) (πstar : Equiv.Perm (Fin n)) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    HasDerivWithinAt (fun s => fracCost (psAlloc rk s) d)
        (∑ a, d (Sum.inl a) (Sum.inr (eatenItem rk t a))) (Set.Ici t) t ∧
      ∑ a, d (Sum.inl a) (Sum.inr (eatenItem rk t a)) ≤
        (matchingCost πstar d + fracCost (psAlloc rk t) d) / (1 - t) :=
  MMD_PS.lemma_6_4_thm rk d hd πstar t ht0 ht1
