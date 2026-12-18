-- Prove2me | solution 1 for ChaosAutobid.theorem_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:39:20.649712+00:00
-- url     : https://prove2.me/submissions/491aeb8b-bdda-475f-90f1-e755e3fa3993

import Mathlib
import Definitions.hex_b0.hex_f6.Def_ChaosAutobid_Discrete
import Definitions.hex_78.hex_b4.Def_Devaney_chaos


namespace ChaosAutobid.Diag

open ChaosAutobid

section General
variable {n k : ℕ} (I : Instance n k) (m : Fin n → ℝ) (j : Fin k)

lemma topBid_eq_of (w : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hmax : ∀ i, I.bid m i j ≤ I.bid m w j) : I.topBid m j = I.bid m w j := by
  unfold Instance.topBid
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [hres, Option.toFinset_none, Finset.union_empty, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨i, rfl⟩
    · exact hpos
    · exact hmax i
  · apply Finset.le_max'
    simp [hres]

lemma numTop_eq_one (w : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hstrict : ∀ i, i ≠ w → I.bid m i j < I.bid m w j) : I.numTop m j = 1 := by
  have htop := topBid_eq_of I m j w hres hpos (fun i => by
    by_cases h : i = w
    · rw [h]
    · exact (hstrict i h).le)
  unfold Instance.numTop
  rw [hres, htop]
  have : (Finset.univ.filter (fun i => I.bid m i j = I.bid m w j)) = {w} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hne
      exact (hstrict i hne).ne h
    · rintro rfl; rfl
  rw [this]
  simp

lemma item_util_winner (w : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hstrict : ∀ i, i ≠ w → I.bid m i j < I.bid m w j) :
    I.val w j * I.alloc m w j - I.payment m w j = I.val w j - I.compBid m w j := by
  have htop := topBid_eq_of I m j w hres hpos (fun i => by
    by_cases h : i = w
    · rw [h]
    · exact (hstrict i h).le)
  have hnum := numTop_eq_one I m j w hres hpos hstrict
  have ha : I.alloc m w j = 1 := by
    unfold Instance.alloc
    rw [htop, hnum]; simp
  unfold Instance.payment
  rw [ha]; ring

lemma item_util_loser (w i : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hstrict : ∀ i, i ≠ w → I.bid m i j < I.bid m w j) (hi : i ≠ w) :
    I.val i j * I.alloc m i j - I.payment m i j = 0 := by
  have htop := topBid_eq_of I m j w hres hpos (fun i => by
    by_cases h : i = w
    · rw [h]
    · exact (hstrict i h).le)
  have ha : I.alloc m i j = 0 := by
    unfold Instance.alloc
    rw [htop, if_neg (hstrict i hi).ne]
  unfold Instance.payment
  rw [ha]; ring

/-- For two bidders, the competing bid faced by `w` is the other bidder's bid (if nonnegative). -/
lemma compBid_two (I : Instance 2 k) (m : Fin 2 → ℝ) (j : Fin k) (w : Fin 2)
    (hres : I.reserve j = none) (hnn : 0 ≤ I.bid m (1 - w) j) :
    I.compBid m w j = I.bid m (1 - w) j := by
  unfold Instance.compBid
  have hE : (Finset.univ.erase w) = {1 - w} := by
    ext i; fin_cases w <;> fin_cases i <;> simp
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [hE, hres, Option.toFinset_none, Finset.union_empty, Finset.image_singleton,
      Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hnn
    · exact le_rfl
  · apply Finset.le_max'; simp [hE, hres]

end General

lemma instance9_utility_diag (v : ℝ) (hv : 1 < v) (m : ℝ) (hm : 0 < m) (i : Fin 2) :
    (instance9 v hv).toSystem.utility (fun _ => m) i = v - m := by
  set I := instance9 v hv with hI
  have hres : ∀ j, I.reserve j = none := fun _ => rfl
  have hbid : ∀ a b : Fin 2, I.bid (fun _ => m) a b = m * (if a = b then v else 1) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, Instance.bid, instance9]
  have hval : ∀ a b : Fin 2, I.val a b = (if a = b then v else 1) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, instance9]
  have hstrict : ∀ j : Fin 2, ∀ a, a ≠ j → I.bid (fun _ => m) a j < I.bid (fun _ => m) j j := by
    intro j a ha
    rw [hbid, hbid, if_neg ha, if_pos rfl]; nlinarith
  have hpos : ∀ j : Fin 2, 0 ≤ I.bid (fun _ => m) j j := by
    intro j; rw [hbid, if_pos rfl]; positivity
  unfold System.utility Instance.toSystem
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold Instance.utility
  rw [Fin.sum_univ_two]
  have h1 : ∀ j : Fin 2, I.compBid (fun _ => m) j j = m := by
    intro j
    rw [compBid_two I _ j j (hres j) (by rw [hbid]; split_ifs <;> positivity), hbid]
    fin_cases j <;> simp
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [item_util_winner I _ 0 0 (hres 0) (hpos 0) (hstrict 0),
      item_util_loser I _ 1 1 0 (hres 1) (hpos 1) (hstrict 1) (by decide), h1, hval]
    simp
  · simp only [Fin.mk_one, Fin.isValue]
    rw [item_util_loser I _ 0 0 1 (hres 0) (hpos 0) (hstrict 0) (by decide),
      item_util_winner I _ 1 1 (hres 1) (hpos 1) (hstrict 1), h1, hval]
    simp

lemma instanceRicker_utility_diag (k : ℝ) (hk : 1 < k) (m : ℝ) (hm : 0 < m) (i : Fin 2) :
    (instanceRicker k hk).toSystem.utility (fun _ => m) i = 1 - m / k := by
  set I := instanceRicker k hk with hI
  have hk0 : 0 < k := by linarith
  have hres : ∀ j, I.reserve j = none := fun _ => rfl
  have hbid : ∀ a b : Fin 2, I.bid (fun _ => m) a b = m * (if a = b then 1 else 1 / k) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, Instance.bid, instanceRicker]
  have hval : ∀ a b : Fin 2, I.val a b = (if a = b then 1 else 1 / k) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, instanceRicker]
  have hlt : 1 / k < 1 := by rw [div_lt_one hk0]; exact hk
  have hstrict : ∀ j : Fin 2, ∀ a, a ≠ j → I.bid (fun _ => m) a j < I.bid (fun _ => m) j j := by
    intro j a ha
    rw [hbid, hbid, if_neg ha, if_pos rfl]; nlinarith
  have hpos : ∀ j : Fin 2, 0 ≤ I.bid (fun _ => m) j j := by
    intro j; rw [hbid, if_pos rfl]; positivity
  unfold System.utility Instance.toSystem
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold Instance.utility
  rw [Fin.sum_univ_two]
  have h1 : ∀ j : Fin 2, I.compBid (fun _ => m) j j = m / k := by
    intro j
    rw [compBid_two I _ j j (hres j) (by rw [hbid]; split_ifs <;> positivity), hbid]
    fin_cases j <;> simp <;> ring
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [item_util_winner I _ 0 0 (hres 0) (hpos 0) (hstrict 0),
      item_util_loser I _ 1 1 0 (hres 1) (hpos 1) (hstrict 1) (by decide), h1, hval]
    simp
  · simp only [Fin.mk_one, Fin.isValue]
    rw [item_util_loser I _ 0 0 1 (hres 0) (hpos 0) (hstrict 0) (by decide),
      item_util_winner I _ 1 1 (hres 1) (hpos 1) (hstrict 1), h1, hval]
    simp

lemma map9_eq (v : ℝ) (hv : 1 < v) (η m : ℝ) (hm : 0 < m) :
    map9 v hv η m = m * Real.exp (η * (v - m)) := by
  unfold map9 System.entropicStep
  rw [instance9_utility_diag v hv m hm]

lemma rickerDiag_eq (k : ℝ) (hk : 1 < k) (η m : ℝ) (hm : 0 < m) :
    rickerDiag k hk η m = m * Real.exp (η * (1 - m / k)) := by
  unfold rickerDiag System.entropicStep
  rw [instanceRicker_utility_diag k hk m hm]

lemma entropicStep9_diag (v : ℝ) (hv : 1 < v) (η m : ℝ) (hm : 0 < m) :
    (instance9 v hv).toSystem.entropicStep η (fun _ => m) = fun _ => map9 v hv η m := by
  funext i
  unfold map9 System.entropicStep
  rw [instance9_utility_diag v hv m hm, instance9_utility_diag v hv m hm]

lemma entropicStepRicker_diag (k : ℝ) (hk : 1 < k) (η m : ℝ) (hm : 0 < m) :
    (instanceRicker k hk).toSystem.entropicStep η (fun _ => m) = fun _ => rickerDiag k hk η m := by
  funext i
  unfold rickerDiag System.entropicStep
  rw [instanceRicker_utility_diag k hk m hm, instanceRicker_utility_diag k hk m hm]


open ChaosAutobid Filter Topology

/-- smooth extension of the diagonal map of (9) -/
noncomputable def f9 (v η : ℝ) (t : ℝ) : ℝ := t * Real.exp (η * (v - t))

lemma f9_pos (v η t : ℝ) (ht : 0 < t) : 0 < f9 v η t := by unfold f9; positivity

lemma map9_eq_f9 (v : ℝ) (hv : 1 < v) (η t : ℝ) (ht : 0 < t) : map9 v hv η t = f9 v η t :=
  map9_eq v hv η t ht

lemma map9_iter_eq (v : ℝ) (hv : 1 < v) (η t : ℝ) (ht : 0 < t) (n : ℕ) :
    (map9 v hv η)^[n] t = (f9 v η)^[n] t ∧ 0 < (f9 v η)^[n] t := by
  induction n with
  | zero => exact ⟨rfl, ht⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
    exact ⟨map9_eq_f9 v hv η _ ih.2, f9_pos v η _ ih.2⟩

lemma hasDerivAt_f9 (v η t : ℝ) :
    HasDerivAt (f9 v η) (Real.exp (η * (v - t)) * (1 - η * t)) t := by
  have h1 : HasDerivAt (fun t => η * (v - t)) (-η) t := by
    have := ((hasDerivAt_id t).const_sub v).const_mul η
    simpa using this
  have h2 := (h1.exp)
  have h3 : HasDerivAt (f9 v η) (1 * Real.exp (η * (v - t)) + t * (Real.exp (η * (v - t)) * -η)) t :=
    (hasDerivAt_id t).mul h2
  convert h3 using 1; ring

lemma f9_three (v η t : ℝ) :
    (f9 v η)^[3] t = t * Real.exp (η * (3 * v - t - f9 v η t - f9 v η (f9 v η t))) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold f9
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

lemma f9_gt_v (v η t : ℝ) (hη : 1 ≤ η) (ht1 : 1 < t) (htv : t < v) : v < f9 v η t := by
  unfold f9
  have hd : 0 < v - t := by linarith
  have h1 : 1 + η * (v - t) ≤ Real.exp (η * (v - t)) := by
    have := Real.add_one_le_exp (η * (v - t)); linarith
  have h2 : v - t ≤ η * (v - t) := by nlinarith
  have ht0 : 0 < t := by linarith
  have h3 : v < t * (1 + (v - t)) := by nlinarith
  nlinarith

theorem period3_point (v : ℝ) (hv : 1 < v) (η : ℝ)
    (hη : max 1 (Real.log (3 * v - 1) / (v - 1)) ≤ η) :
    ∃ m ∈ Set.Ioo 1 v, (map9 v hv η)^[3] m = m ∧ map9 v hv η m ≠ m ∧
      (map9 v hv η)^[2] m ≠ map9 v hv η m := by
  have hη1 : 1 ≤ η := le_trans (le_max_left _ _) hη
  have hηl : Real.log (3 * v - 1) / (v - 1) ≤ η := le_trans (le_max_right _ _) hη
  have hv1 : 0 < v - 1 := by linarith
  set f := f9 v η with hfdef
  set g : ℝ → ℝ := fun t => 3 * v - t - f t - f (f t) with hg
  have hfc : Continuous f := by
    rw [hfdef]; unfold f9; fun_prop
  have hgc : Continuous g := by
    rw [hg]; fun_prop
  -- g(1) < 0
  have hf1 : 3 * v - 1 ≤ f 1 := by
    rw [hfdef]; unfold f9
    rw [one_mul]
    have : Real.log (3 * v - 1) ≤ η * (v - 1) := by
      rw [div_le_iff₀ hv1] at hηl; linarith
    calc 3 * v - 1 = Real.exp (Real.log (3 * v - 1)) := by
          rw [Real.exp_log]; linarith
      _ ≤ _ := Real.exp_le_exp.2 this
  have hg1 : g 1 < 0 := by
    have : 0 < f (f 1) := f9_pos v η _ (f9_pos v η 1 one_pos)
    simp only [hg]; linarith
  -- g(v) = 0
  have hfv : f v = v := by rw [hfdef]; unfold f9; simp
  have hgv : g v = 0 := by simp only [hg]; rw [hfv, hfv]; ring
  -- g'(v) < 0
  set a := 1 - η * v with ha
  have hfd : ∀ t, HasDerivAt f (Real.exp (η * (v - t)) * (1 - η * t)) t := hasDerivAt_f9 v η
  have hfdv : HasDerivAt f a v := by
    have := hfd v; simpa [ha] using this
  have hffd : HasDerivAt (f ∘ f) (a * a) v := by
    have h := (hfd (f v)).comp v hfdv
    rw [hfv] at h
    exact h.congr_deriv (by rw [sub_self, mul_zero, Real.exp_zero, one_mul])
  have hgd : HasDerivAt g (-1 - a - a * a) v := by
    have := (((hasDerivAt_const v (3 * v)).sub (hasDerivAt_id' v)).sub hfdv).sub hffd
    exact this.congr_deriv (by ring)
  have hneg : -1 - a - a * a < 0 := by nlinarith [sq_nonneg (a + 1/2)]
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hgd).eventually (gt_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsl
  obtain ⟨ε, hε, hball⟩ := hsl
  set t0 := v - min (ε / 2) ((v - 1) / 2) with ht0
  have hmin_pos : 0 < min (ε / 2) ((v - 1) / 2) := lt_min (by linarith) (by linarith)
  have ht0v : t0 < v := by rw [ht0]; linarith
  have ht01 : 1 < t0 := by
    rw [ht0]; have := min_le_right (ε / 2) ((v - 1) / 2); linarith
  have hgt0 : 0 < g t0 := by
    have hdist : dist t0 v < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have := min_le_left (ε / 2) ((v - 1) / 2); rw [ht0]; linarith
    have hs := hball hdist (by simp; linarith)
    rw [slope_def_field] at hs
    rw [hgv] at hs
    have hden : t0 - v < 0 := by linarith
    have := (div_neg_iff.1 hs)
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith
  -- IVT on [1, t0]
  obtain ⟨m, hm, hgm⟩ : ∃ m ∈ Set.Icc 1 t0, g m = 0 :=
    intermediate_value_Icc ht01.le hgc.continuousOn ⟨hg1.le, hgt0.le⟩
  have hm1 : 1 < m := by
    rcases eq_or_lt_of_le hm.1 with h | h
    · rw [← h] at hgm; linarith
    · exact h
  have hmv : m < v := lt_of_le_of_lt hm.2 ht0v
  have hm0 : 0 < m := by linarith
  refine ⟨m, ⟨hm1, hmv⟩, ?_, ?_, ?_⟩
  · rw [(map9_iter_eq v hv η m hm0 3).1, f9_three]
    have : 3 * v - m - f9 v η m - f9 v η (f9 v η m) = 0 := hgm
    rw [this]; simp
  · rw [map9_eq_f9 v hv η m hm0]
    have := f9_gt_v v η m hη1 hm1 hmv; linarith
  · rw [(map9_iter_eq v hv η m hm0 2).1, map9_eq_f9 v hv η m hm0]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    have hfm := f9_gt_v v η m hη1 hm1 hmv
    intro h
    -- f (f m) = f m  ⇒ exp(η (v - f m)) = 1 ⇒ f m = v
    have hpos := f9_pos v η m hm0
    rw [show f9 v η (f9 v η m) = f9 v η m * Real.exp (η * (v - f9 v η m)) from rfl] at h
    have h' : Real.exp (η * (v - f9 v η m)) = 1 := by
      have h2 : f9 v η m * Real.exp (η * (v - f9 v η m)) = f9 v η m * 1 := by rw [mul_one]; exact h
      exact mul_left_cancel₀ hpos.ne' h2
    rw [Real.exp_eq_one_iff] at h'
    have : η * (v - f9 v η m) < 0 := by
      have : v - f9 v η m < 0 := by linarith
      nlinarith
    linarith

theorem period3_minimalPeriod (v : ℝ) (hv : 1 < v) (η : ℝ)
    (hη : max 1 (Real.log (3 * v - 1) / (v - 1)) ≤ η) :
    ∃ m ∈ Set.Ioo 1 v, Function.minimalPeriod (map9 v hv η) m = 3 := by
  obtain ⟨m, hm, h3, h1, -⟩ := period3_point v hv η hη
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨m, hm, Function.minimalPeriod_eq_prime h3 h1⟩

end ChaosAutobid.Diag


open Set Function

namespace DVHorseshoe

set_option linter.unusedSectionVars false

/-- Hypotheses of an expanding two-interval horseshoe. -/
structure HS (G : ℝ → ℝ) (a b c d μ : ℝ) : Prop where
  hab : a ≤ b
  hbc : b < c
  hcd : c ≤ d
  cont : Continuous G
  covA : Icc a d ⊆ G '' Icc a b
  covB : Icc a d ⊆ G '' Icc c d
  hμ : 1 < μ
  expA : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, G x ∈ Icc a d → G y ∈ Icc a d →
    μ * |x - y| ≤ |G x - G y|
  expB : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, G x ∈ Icc a d → G y ∈ Icc a d →
    μ * |x - y| ≤ |G x - G y|

/-- The symbol sets. -/
def sym (a b c d : ℝ) (t : Bool) : Set ℝ := if t then Icc c d else Icc a b

/-- The invariant set. -/
def Lam (G : ℝ → ℝ) (a b c d : ℝ) : Set ℝ := {x | ∀ n, G^[n] x ∈ Icc a b ∪ Icc c d}

/-- The itinerary. -/
noncomputable def itin (G : ℝ → ℝ) (c : ℝ) (x : ℝ) (n : ℕ) : Bool := decide (c ≤ G^[n] x)

section
variable {G : ℝ → ℝ} {a b c d μ : ℝ} (H : HS G a b c d μ)
include H

lemma sym_subset (t : Bool) : sym a b c d t ⊆ Icc a d := by
  have := H.hab; have := H.hbc; have := H.hcd
  cases t
  · intro x hx; simp only [sym] at hx; exact ⟨hx.1, by linarith [hx.2]⟩
  · intro x hx; simp only [sym] at hx; exact ⟨by linarith [hx.1], hx.2⟩

lemma sym_subset_union (t : Bool) : sym a b c d t ⊆ Icc a b ∪ Icc c d := by
  cases t
  · intro x hx; exact Or.inl hx
  · intro x hx; exact Or.inr hx

lemma union_subset : Icc a b ∪ Icc c d ⊆ Icc a d := by
  rintro x (hx | hx)
  · exact sym_subset H false hx
  · exact sym_subset H true hx

lemma cover (t : Bool) : Icc a d ⊆ G '' sym a b c d t := by
  cases t
  · exact H.covA
  · exact H.covB

lemma exp_sym (t : Bool) (x y : ℝ) (hx : x ∈ sym a b c d t) (hy : y ∈ sym a b c d t)
    (hGx : G x ∈ Icc a d) (hGy : G y ∈ Icc a d) : μ * |x - y| ≤ |G x - G y| := by
  cases t
  · exact H.expA x hx y hy hGx hGy
  · exact H.expB x hx y hy hGx hGy

lemma sym_closed (t : Bool) : IsClosed (sym a b c d t) := by
  cases t
  · exact isClosed_Icc
  · exact isClosed_Icc

lemma sym_nonempty (t : Bool) : (sym a b c d t).Nonempty := by
  cases t
  · exact ⟨a, le_refl a, H.hab⟩
  · exact ⟨c, le_refl c, H.hcd⟩

lemma sym_sep {t t' : Bool} (htt : t ≠ t') {x y : ℝ} (hx : x ∈ sym a b c d t)
    (hy : y ∈ sym a b c d t') : c - b ≤ |x - y| := by
  have hbc := H.hbc
  cases t <;> cases t' <;> simp_all [sym]
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

lemma mem_sym_iff (t : Bool) {x : ℝ} (hx : x ∈ sym a b c d t) : decide (c ≤ x) = t := by
  have := H.hbc
  cases t
  · simp only [sym] at hx
    simp only [decide_eq_false_iff_not, not_le]; linarith [hx.2]
  · simp only [sym] at hx
    simp only [decide_eq_true_eq]; exact hx.1

lemma mem_sym_itin {x : ℝ} (hx : x ∈ Lam G a b c d) (n : ℕ) :
    G^[n] x ∈ sym a b c d (itin G c x n) := by
  rcases hx n with h | h
  · have : itin G c x n = false := mem_sym_iff H false (x := G^[n] x) h
    rw [this]; exact h
  · have : itin G c x n = true := mem_sym_iff H true (x := G^[n] x) h
    rw [this]; exact h

/-- contraction along agreeing symbols -/
lemma contraction : ∀ (n : ℕ) (t : ℕ → Bool) (x y : ℝ),
    (∀ i < n, G^[i] x ∈ sym a b c d (t i) ∧ G^[i] y ∈ sym a b c d (t i)) →
    G^[n] x ∈ Icc a d → G^[n] y ∈ Icc a d → μ ^ n * |x - y| ≤ |G^[n] x - G^[n] y| := by
  intro n
  induction n with
  | zero => intro t x y _ _ _; simp
  | succ n ih =>
    intro t x y h hx hy
    have h0 := h 0 (Nat.succ_pos n)
    simp only [iterate_zero, id_eq] at h0
    have hGx : G x ∈ Icc a d ∧ G y ∈ Icc a d := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp only [zero_add, iterate_one] at hx hy; exact ⟨hx, hy⟩
      · have h1 := h 1 (by omega)
        simp only [iterate_one] at h1
        exact ⟨sym_subset H _ h1.1, sym_subset H _ h1.2⟩
    have hih := ih (fun i => t (i + 1)) (G x) (G y)
      (fun i hi => by
        have := h (i + 1) (by omega)
        rw [iterate_succ_apply, iterate_succ_apply] at this
        exact this)
      (by rw [← iterate_succ_apply]; exact hx) (by rw [← iterate_succ_apply]; exact hy)
    rw [← iterate_succ_apply, ← iterate_succ_apply] at hih
    have hμ0 : 0 ≤ μ ^ n := pow_nonneg (by linarith [H.hμ]) n
    have hexp := exp_sym H (t 0) x y h0.1 h0.2 hGx.1 hGx.2
    calc μ ^ (n + 1) * |x - y| = μ ^ n * (μ * |x - y|) := by ring
      _ ≤ μ ^ n * |G x - G y| := mul_le_mul_of_nonneg_left hexp hμ0
      _ ≤ _ := hih

lemma abs_sub_le_of_Icc {u v : ℝ} (hu : u ∈ Icc a d) (hv : v ∈ Icc a d) : |u - v| ≤ d - a := by
  rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

lemma close (n : ℕ) {x y : ℝ} (hx : x ∈ Lam G a b c d) (hy : y ∈ Lam G a b c d)
    (h : ∀ i < n, itin G c x i = itin G c y i) : |x - y| ≤ (d - a) / μ ^ n := by
  have hμn : 0 < μ ^ n := pow_pos (by linarith [H.hμ]) n
  have hc := contraction H n (itin G c x) x y
    (fun i hi => ⟨mem_sym_itin H hx i, by rw [h i hi]; exact mem_sym_itin H hy i⟩)
    (union_subset H (hx n)) (union_subset H (hy n))
  rw [le_div_iff₀ hμn, mul_comm]
  exact hc.trans (abs_sub_le_of_Icc H (union_subset H (hx n)) (union_subset H (hy n)))

lemma small {ε : ℝ} (hε : 0 < ε) : ∃ n, 0 < n ∧ (d - a) / μ ^ n < ε := by
  have hμ := H.hμ
  have hda : 0 ≤ d - a := by linarith [H.hab, H.hbc, H.hcd]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (d - a + 1) by positivity)
    (show 1 / μ < 1 by rw [div_lt_one (by linarith)]; exact hμ)
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  have h1 : (1 / μ) ^ (n + 1) ≤ (1 / μ) ^ n :=
    pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by linarith)]; linarith) (by omega)
  have : (d - a) / μ ^ (n + 1) = (d - a) * (1 / μ) ^ (n + 1) := by
    rw [one_div_pow, mul_one_div]
  rw [this]
  calc (d - a) * (1 / μ) ^ (n + 1) ≤ (d - a + 1) * (1 / μ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (d - a + 1) * (1 / μ) ^ n := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ < (d - a + 1) * (ε / (d - a + 1)) := mul_lt_mul_of_pos_left hn (by linarith)
    _ = ε := by field_simp

/-- every symbol sequence is realized -/
lemma exists_follows (s : ℕ → Bool) : ∃ x, ∀ n, G^[n] x ∈ sym a b c d (s n) := by
  have back : ∀ n m (y : ℝ), y ∈ sym a b c d (s (m + n)) →
      ∃ x, ∀ i ≤ n, G^[i] x ∈ sym a b c d (s (m + i)) := by
    intro n
    induction n with
    | zero =>
      intro m y hy; refine ⟨y, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this; simpa using hy
    | succ n ih =>
      intro m y hy
      obtain ⟨x', hx'⟩ := ih (m + 1) y (by rw [show m + 1 + n = m + (n + 1) by ring]; exact hy)
      have h0 := hx' 0 (Nat.zero_le _)
      simp only [iterate_zero, id_eq, add_zero] at h0
      obtain ⟨x, hx, hGx⟩ := cover H (s m) (sym_subset H _ h0)
      refine ⟨x, fun i hi => ?_⟩
      rcases i with _ | j
      · simpa using hx
      · rw [iterate_succ_apply, hGx]
        have := hx' j (by omega)
        rw [show m + 1 + j = m + (j + 1) by ring] at this
        exact this
  let K : ℕ → Set ℝ := fun n => ⋂ (i : ℕ) (_ : i ≤ n), (G^[i]) ⁻¹' sym a b c d (s i)
  have hKmem : ∀ n x, x ∈ K n ↔ ∀ i ≤ n, G^[i] x ∈ sym a b c d (s i) := by
    intro n x; simp [K]
  have hK : (⋂ n, K n).Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    · intro n x hx; rw [hKmem] at hx ⊢; exact fun i hi => hx i (by omega)
    · intro n
      obtain ⟨y, hy⟩ := sym_nonempty H (s n)
      obtain ⟨x, hx⟩ := back n 0 y (by simpa using hy)
      exact ⟨x, (hKmem n x).2 (fun i hi => by simpa using hx i hi)⟩
    · apply (isCompact_Icc (a := a) (b := d)).of_isClosed_subset
      · exact isClosed_iInter fun i => isClosed_iInter fun _ =>
          (sym_closed H _).preimage (H.cont.iterate i)
      · intro x hx; rw [hKmem] at hx
        have := hx 0 le_rfl; simp only [iterate_zero, id_eq] at this
        exact sym_subset H _ this
    · intro n
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
          (sym_closed H _).preimage (H.cont.iterate i)
  obtain ⟨x, hx⟩ := hK
  rw [mem_iInter] at hx
  exact ⟨x, fun n => (hKmem n x).1 (hx n) n le_rfl⟩

lemma follows_mem {s : ℕ → Bool} {x : ℝ} (h : ∀ n, G^[n] x ∈ sym a b c d (s n)) :
    x ∈ Lam G a b c d := fun n => sym_subset_union H _ (h n)

lemma follows_itin {s : ℕ → Bool} {x : ℝ} (h : ∀ n, G^[n] x ∈ sym a b c d (s n)) :
    itin G c x = s := by
  funext n; exact mem_sym_iff H (s n) (h n)

lemma follows_unique {s : ℕ → Bool} {x y : ℝ} (hx : ∀ n, G^[n] x ∈ sym a b c d (s n))
    (hy : ∀ n, G^[n] y ∈ sym a b c d (s n)) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, -, hn⟩ := small H hpos
  have := close H n (follows_mem H hx) (follows_mem H hy)
    (fun i _ => by rw [follows_itin H hx, follows_itin H hy])
  linarith

lemma follows_shift {s : ℕ → Bool} {x : ℝ} (h : ∀ n, G^[n] x ∈ sym a b c d (s n)) (n : ℕ) :
    ∀ i, G^[i] (G^[n] x) ∈ sym a b c d (s (i + n)) := by
  intro i; rw [← iterate_add_apply]; exact h (i + n)

lemma itin_follows {x : ℝ} (hx : x ∈ Lam G a b c d) :
    ∀ n, G^[n] x ∈ sym a b c d (itin G c x n) := mem_sym_itin H hx

theorem lam_nonempty : (Lam G a b c d).Nonempty := by
  obtain ⟨x, hx⟩ := exists_follows H (fun _ => false)
  exact ⟨x, follows_mem H hx⟩

theorem lam_mapsTo : MapsTo G (Lam G a b c d) (Lam G a b c d) := by
  intro x hx n; rw [← iterate_succ_apply]; exact hx (n + 1)

theorem lam_compact : IsCompact (Lam G a b c d) := by
  apply (isCompact_Icc (a := a) (b := d)).of_isClosed_subset
  · have : Lam G a b c d = ⋂ n, (G^[n]) ⁻¹' (Icc a b ∪ Icc c d) := by
      ext x; simp [Lam]
    rw [this]
    exact isClosed_iInter fun n =>
      (isClosed_Icc.union isClosed_Icc).preimage (H.cont.iterate n)
  · intro x hx; have := hx 0; simp only [iterate_zero, id_eq] at this
    exact union_subset H this

theorem lam_chaotic : Devaney.Chaotic (Lam G a b c d) G := by
  refine ⟨?_, ?_, ?_⟩
  · -- sensitivity
    refine ⟨(c - b) / 2, by linarith [H.hbc], fun x hx ε hε => ?_⟩
    obtain ⟨n, -, hn⟩ := small H hε
    let s : ℕ → Bool := fun i => if i = n then !(itin G c x n) else itin G c x i
    obtain ⟨y, hy⟩ := exists_follows H s
    have hyL := follows_mem H hy
    have hyi := follows_itin H hy
    refine ⟨y, hyL, ?_, n, ?_⟩
    · rw [Real.dist_eq]
      have := close H n hx hyL (fun i hi => by
        rw [hyi]; simp only [s, if_neg (Nat.ne_of_lt hi)])
      linarith
    · rw [Real.dist_eq]
      have h1 := mem_sym_itin H hx n
      have h2 := hy n
      simp only [s, if_pos rfl] at h2
      have := sym_sep H (t := itin G c x n) (t' := !(itin G c x n))
        (by cases itin G c x n <;> simp) h1 h2
      linarith [H.hbc]
  · -- transitivity
    rintro U V hU hV ⟨x, hxU, hx⟩ ⟨w, hwV, hw⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hxU
    obtain ⟨n, hn0, hn⟩ := small H hε
    let s : ℕ → Bool := fun i => if i < n then itin G c x i else itin G c w (i - n)
    obtain ⟨y, hy⟩ := exists_follows H s
    have hyL := follows_mem H hy
    have hyi := follows_itin H hy
    refine ⟨n, hn0, G^[n] y, ⟨y, ⟨hball ?_, hyL⟩, rfl⟩, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
      have := close H n hx hyL (fun i hi => by rw [hyi]; simp only [s, if_pos hi])
      linarith
    · have hsh := follows_shift H hy n
      have : G^[n] y = w := by
        apply follows_unique H (s := itin G c w) _ (itin_follows H hw)
        intro i
        have := hsh i
        simp only [s, show ¬ (i + n < n) by omega, if_false, Nat.add_sub_cancel] at this
        exact this
      rw [this]; exact hwV
  · -- dense periodic points
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn0, hn⟩ := small H hε
    let s : ℕ → Bool := fun i => itin G c x (i % n)
    obtain ⟨y, hy⟩ := exists_follows H s
    have hyL := follows_mem H hy
    have hyi := follows_itin H hy
    refine ⟨y, ⟨hyL, n, hn0, ?_⟩, ?_⟩
    · apply follows_unique H (s := s) _ hy
      intro i
      have := follows_shift H hy n i
      simp only [s, Nat.add_mod_right] at this ⊢
      exact this
    · rw [Real.dist_eq]
      have := close H n hx hyL (fun i hi => by
        rw [hyi]; simp only [s, Nat.mod_eq_of_lt hi])
      linarith

end

end DVHorseshoe


open Set Function

namespace DVLift

lemma iter_G {f G : ℝ → ℝ} (hG : ∀ x, G x = f (f x)) (n : ℕ) (x : ℝ) :
    G^[n] x = f^[2 * n] x := by
  have : G = f^[2] := funext fun x => by simp [hG]
  rw [this, iterate_mul]

theorem lift_chaotic {f G : ℝ → ℝ} (hf : Continuous f) (hG : ∀ x, G x = f (f x))
    {L : Set ℝ} (hLc : IsCompact L) (hLm : MapsTo G L L) (hch : Devaney.Chaotic L G) :
    IsCompact (L ∪ f '' L) ∧ MapsTo f (L ∪ f '' L) (L ∪ f '' L) ∧
      Devaney.Chaotic (L ∪ f '' L) f := by
  obtain ⟨⟨δ, hδ, hsens⟩, htr, hper⟩ := hch
  refine ⟨hLc.union (hLc.image hf), ?_, ?_, ?_, ?_⟩
  · rintro x (hx | ⟨y, hy, rfl⟩)
    · exact Or.inr ⟨x, hx, rfl⟩
    · left; rw [← hG]; exact hLm hy
  · -- sensitivity
    refine ⟨δ, hδ, ?_⟩
    rintro x (hx | ⟨x', hx', rfl⟩) ε hε
    · obtain ⟨y, hy, hxy, n, hn⟩ := hsens x hx ε hε
      refine ⟨y, Or.inl hy, hxy, 2 * n, ?_⟩
      rw [← iter_G hG, ← iter_G hG]; exact hn
    · obtain ⟨ε', hε', hcont⟩ := Metric.continuous_iff.1 hf x' ε hε
      obtain ⟨y, hy, hxy, n, hn⟩ := hsens x' hx' (min ε' δ) (lt_min hε' hδ)
      rcases n with _ | n
      · simp only [iterate_zero, id_eq] at hn
        exact absurd (hxy.trans_le (min_le_right _ _)) (not_lt.2 hn.le)
      refine ⟨f y, Or.inr ⟨y, hy, rfl⟩, ?_, 2 * n + 1, ?_⟩
      · rw [dist_comm]; exact hcont y (by rw [dist_comm]; exact hxy.trans_le (min_le_left _ _))
      · rw [← iterate_succ_apply, ← iterate_succ_apply,
          show (2 * n + 1).succ = 2 * (n + 1) by omega, ← iter_G hG, ← iter_G hG]
        exact hn
  · -- transitivity
    -- reduce a point of the big set in an open set to a point of L in an open set
    have red : ∀ W : Set ℝ, IsOpen W → (W ∩ (L ∪ f '' L)).Nonempty →
        (∃ p ∈ L, p ∈ W) ∨ (∃ p ∈ L, f p ∈ W) := by
      rintro W hW ⟨p, hpW, hp | ⟨p', hp', rfl⟩⟩
      · exact Or.inl ⟨p, hp, hpW⟩
      · exact Or.inr ⟨p', hp', hpW⟩
    intro U V hU hV hUne hVne
    have hU' : IsOpen (f ⁻¹' U) := hU.preimage hf
    have hV' : IsOpen (f ⁻¹' V) := hV.preimage hf
    rcases red U hU hUne with ⟨u, hu, huU⟩ | ⟨u, hu, huU⟩ <;>
      rcases red V hV hVne with ⟨v, hv, hvV⟩ | ⟨v, hv, hvV⟩
    · obtain ⟨k, hk, z, ⟨y, ⟨hyU, hy⟩, rfl⟩, hzV⟩ := htr U V hU hV ⟨u, huU, hu⟩ ⟨v, hvV, hv⟩
      refine ⟨2 * k, by omega, f^[2 * k] y, ⟨y, ⟨hyU, Or.inl hy⟩, rfl⟩, ?_⟩
      rw [← iter_G hG]; exact hzV
    · obtain ⟨k, hk, z, ⟨y, ⟨hyU, hy⟩, rfl⟩, hzV⟩ :=
        htr U (f ⁻¹' V) hU hV' ⟨u, huU, hu⟩ ⟨v, hvV, hv⟩
      refine ⟨2 * k + 1, by omega, f^[2 * k + 1] y, ⟨y, ⟨hyU, Or.inl hy⟩, rfl⟩, ?_⟩
      rw [iterate_succ_apply', ← iter_G hG]; exact hzV
    · obtain ⟨k, hk, z, ⟨y, ⟨hyU, hy⟩, rfl⟩, hzV⟩ :=
        htr (f ⁻¹' U) V hU' hV ⟨u, huU, hu⟩ ⟨v, hvV, hv⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨2 * j + 1, by omega, f^[2 * j + 1] (f y), ⟨f y, ⟨hyU, Or.inr ⟨y, hy, rfl⟩⟩, rfl⟩, ?_⟩
      rw [← iterate_succ_apply, show (2 * j + 1).succ = 2 * (j + 1) by omega, ← iter_G hG]
      exact hzV
    · obtain ⟨k, hk, z, ⟨y, ⟨hyU, hy⟩, rfl⟩, hzV⟩ :=
        htr (f ⁻¹' U) (f ⁻¹' V) hU' hV' ⟨u, huU, hu⟩ ⟨v, hvV, hv⟩
      refine ⟨2 * k, by omega, f^[2 * k] (f y), ⟨f y, ⟨hyU, Or.inr ⟨y, hy, rfl⟩⟩, rfl⟩, ?_⟩
      rw [← iterate_succ_apply, iterate_succ_apply', ← iter_G hG]; exact hzV
  · -- dense periodic points
    have hsub : Devaney.Per L G ⊆ Devaney.Per (L ∪ f '' L) f := by
      rintro y ⟨hy, n, hn, hyn⟩
      exact ⟨Or.inl hy, 2 * n, by omega, by rw [← iter_G hG]; exact hyn⟩
    have hsub' : f '' Devaney.Per L G ⊆ Devaney.Per (L ∪ f '' L) f := by
      rintro _ ⟨y, ⟨hy, n, hn, hyn⟩, rfl⟩
      refine ⟨Or.inr ⟨y, hy, rfl⟩, 2 * n, by omega, ?_⟩
      rw [← iterate_succ_apply, iterate_succ_apply', ← iter_G hG, hyn]
    rintro x (hx | ⟨x', hx', rfl⟩)
    · exact closure_mono hsub (hper hx)
    · exact closure_mono hsub' (mem_closure_image hf.continuousAt (hper hx'))

end DVLift


open Set Function Real

namespace DVRicker

/-- normalized Ricker map with growth rate 10 -/
noncomputable def rk (y : ℝ) : ℝ := y * Real.exp (10 * (1 - y))

/-- its second iterate -/
noncomputable def Gk (y : ℝ) : ℝ := rk (rk y)

lemma rk_continuous : Continuous rk := by unfold rk; fun_prop

lemma Gk_continuous : Continuous Gk := by
  unfold Gk; exact rk_continuous.comp rk_continuous

lemma rk_pos {y : ℝ} (hy : 0 < y) : 0 < rk y := mul_pos hy (Real.exp_pos _)

lemma hasDerivAt_rk (y : ℝ) :
    HasDerivAt rk (Real.exp (10 * (1 - y)) * (1 - 10 * y)) y := by
  have h1 : HasDerivAt (fun y : ℝ => 10 * (1 - y)) (10 * (-1)) y :=
    ((hasDerivAt_id y).const_sub 1).const_mul 10
  have h2 := h1.exp
  have h3 := (hasDerivAt_id y).mul h2
  unfold rk
  exact h3.congr_deriv (by simp only [id_eq]; ring)

lemma rk_anti : StrictAntiOn rk (Ici (1 / 10)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) rk_continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_rk x).deriv]
  have : 1 - 10 * x < 0 := by have := hx.out; linarith
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) this

lemma rk_mono : StrictMonoOn rk (Icc 0 (1 / 10)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) rk_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_rk x).deriv]
  have : 0 < 1 - 10 * x := by have := hx.2; linarith
  exact mul_pos (Real.exp_pos _) this

lemma e1_lo : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
lemma e1_hi : Real.exp 1 < 2.75 := lt_trans Real.exp_one_lt_d9 (by norm_num)

lemma exp_nat (n : ℕ) : Real.exp (n : ℝ) = Real.exp 1 ^ n := (Real.exp_one_pow n).symm

lemma e4 : 28 ≤ Real.exp 4 ∧ Real.exp 4 ≤ 70 := by
  have h : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← exp_nat]; norm_num
  rw [h]
  have hlo := e1_lo; have hhi := e1_hi
  constructor
  · calc (28 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hlo.le 4
  · calc Real.exp 1 ^ 4 ≤ 2.75 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 4
      _ ≤ 70 := by norm_num

lemma e5 : 143 ≤ Real.exp 5 := by
  have h : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← exp_nat]; norm_num
  rw [h]
  calc (143 : ℝ) ≤ 2.7 ^ 5 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) e1_lo.le 5

lemma e9 : 150 ≤ Real.exp 9 := by
  have h : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← exp_nat]; norm_num
  rw [h]
  calc (150 : ℝ) ≤ 2.7 ^ 9 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) e1_lo.le 9

lemma e10 : 5 ≤ Real.exp 10 := by
  have := Real.add_one_le_exp (10 : ℝ); linarith

/-- values -/
lemma rk_11 : 2 / 5 ≤ rk (11 / 10) ∧ rk (11 / 10) ≤ 41 / 100 := by
  have h : rk (11 / 10) = 11 / 10 / Real.exp 1 := by
    unfold rk; rw [show (10 : ℝ) * (1 - 11 / 10) = -1 by norm_num, Real.exp_neg]; ring
  rw [h]
  have := e1_lo; have := e1_hi
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

lemma rk_75 : 1 / 50 ≤ rk (7 / 5) ∧ rk (7 / 5) ≤ 1 / 20 := by
  have h : rk (7 / 5) = 7 / 5 / Real.exp 4 := by
    unfold rk; rw [show (10 : ℝ) * (1 - 7 / 5) = -4 by norm_num, Real.exp_neg]; ring
  rw [h]
  obtain ⟨h1, h2⟩ := e4
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

lemma rk_35 : 7 / 5 ≤ rk (3 / 5) := by
  have h : rk (3 / 5) = 3 / 5 * Real.exp 4 := by
    unfold rk; rw [show (10 : ℝ) * (1 - 3 / 5) = 4 by norm_num]
  rw [h]; have := e4.1; nlinarith

lemma rk_3 : 0 < rk 3 ∧ rk 3 ≤ 3 / Real.exp 20 := by
  refine ⟨rk_pos (by norm_num), ?_⟩
  unfold rk; rw [show (10 : ℝ) * (1 - 3) = -20 by norm_num, Real.exp_neg]; rw [div_eq_mul_inv]

lemma Gk_35 : Gk (3 / 5) ≤ 3 / 5 := by
  unfold Gk
  have h1 := rk_35
  have : rk (rk (3 / 5)) ≤ rk (7 / 5) :=
    rk_anti.antitoneOn (show (7 / 5 : ℝ) ∈ Ici (1 / 10) by norm_num [mem_Ici])
      (show rk (3 / 5) ∈ Ici (1 / 10) by rw [mem_Ici]; linarith) h1
  linarith [rk_75.2]

lemma Gk_11 : 3 ≤ Gk (11 / 10) := by
  unfold Gk
  obtain ⟨h1, h2⟩ := rk_11
  set z := rk (11 / 10)
  have : Real.exp 5 ≤ Real.exp (10 * (1 - z)) := Real.exp_le_exp.2 (by linarith)
  have := e5
  show 3 ≤ z * Real.exp (10 * (1 - z))
  nlinarith

lemma Gk_75 : 3 ≤ Gk (7 / 5) := by
  unfold Gk
  obtain ⟨h1, h2⟩ := rk_75
  set z := rk (7 / 5)
  have : Real.exp 9 ≤ Real.exp (10 * (1 - z)) := Real.exp_le_exp.2 (by linarith)
  have := e9
  show 3 ≤ z * Real.exp (10 * (1 - z))
  nlinarith

lemma Gk_3 : Gk 3 ≤ 3 / 5 := by
  unfold Gk
  obtain ⟨h1, h2⟩ := rk_3
  set z := rk 3
  have hz : Real.exp (10 * (1 - z)) ≤ Real.exp 10 := Real.exp_le_exp.2 (by linarith)
  have h20 : Real.exp 20 = Real.exp 10 * Real.exp 10 := by rw [← Real.exp_add]; norm_num
  have he := e10
  show z * Real.exp (10 * (1 - z)) ≤ 3 / 5
  have hz2 : z ≤ 3 / (Real.exp 10 * Real.exp 10) := h20 ▸ h2
  have hpos : 0 < Real.exp 10 := Real.exp_pos _
  calc z * Real.exp (10 * (1 - z)) ≤ 3 / (Real.exp 10 * Real.exp 10) * Real.exp 10 :=
        mul_le_mul hz2 hz (Real.exp_pos _).le (by positivity)
    _ = 3 / Real.exp 10 := by field_simp
    _ ≤ 3 / 5 := by rw [div_le_div_iff₀ hpos (by norm_num)]; linarith

lemma covL : Icc (3 / 5 : ℝ) 3 ⊆ Gk '' Icc (3 / 5) (11 / 10) := by
  refine Subset.trans ?_ (intermediate_value_Icc (by norm_num) Gk_continuous.continuousOn)
  exact Icc_subset_Icc Gk_35 Gk_11

lemma covR : Icc (3 / 5 : ℝ) 3 ⊆ Gk '' Icc (7 / 5) 3 := by
  refine Subset.trans ?_ (intermediate_value_Icc' (by norm_num) Gk_continuous.continuousOn)
  exact Icc_subset_Icc Gk_3 Gk_75

/-- derivative of the second iterate -/
noncomputable def Gk' (ζ : ℝ) : ℝ :=
  (Real.exp (10 * (1 - rk ζ)) * (1 - 10 * rk ζ)) * (Real.exp (10 * (1 - ζ)) * (1 - 10 * ζ))

lemma hasDerivAt_Gk (ζ : ℝ) : HasDerivAt Gk (Gk' ζ) ζ := by
  unfold Gk Gk'
  exact (hasDerivAt_rk (rk ζ)).comp ζ (hasDerivAt_rk ζ)

lemma exp_of_deriv {μ x y : ℝ} (hxy : x < y) (hb : ∀ ζ ∈ Ioo x y, μ ≤ |Gk' ζ|) :
    μ * |x - y| ≤ |Gk x - Gk y| := by
  obtain ⟨ζ, hζ, heq⟩ := exists_hasDerivAt_eq_slope Gk Gk' hxy Gk_continuous.continuousOn
    (fun ζ _ => hasDerivAt_Gk ζ)
  have hyx : 0 < y - x := by linarith
  have h1 : Gk y - Gk x = Gk' ζ * (y - x) := by rw [heq]; field_simp
  rw [abs_sub_comm (Gk x), h1, abs_mul, abs_sub_comm x, abs_of_pos hyx]
  exact mul_le_mul_of_nonneg_right (hb ζ hζ) hyx.le

/-- derivative bound on the right interval -/
lemma deriv_bound_R {ζ : ℝ} (hζ1 : 7 / 5 ≤ ζ) (hz0 : 0 ≤ rk ζ) (hz : rk ζ ≤ 1 / 20)
    (hG : 3 / 5 ≤ Gk ζ) : 2 ≤ |Gk' ζ| := by
  unfold Gk' ; unfold Gk at hG
  set z := rk ζ with hzdef
  set E1 := Real.exp (10 * (1 - z))
  set E2 := Real.exp (10 * (1 - ζ))
  have hE1 : 0 < E1 := Real.exp_pos _
  have hE2 : 0 < E2 := Real.exp_pos _
  have hzE : z = ζ * E2 := rfl
  have hGE : rk z = z * E1 := rfl
  rw [hGE, hzE] at hG
  have h1 : 0 < 1 - 10 * z := by linarith
  have h2 : 1 - 10 * ζ < 0 := by linarith
  have : Gk' ζ = -(E1 * E2 * (1 - 10 * z) * (10 * ζ - 1)) := by unfold Gk'; ring
  rw [show (E1 * (1 - 10 * z)) * (E2 * (1 - 10 * ζ)) = -(E1 * E2 * (1 - 10 * z) * (10 * ζ - 1))
    by ring, abs_neg, abs_of_pos (by have : 0 < 10 * ζ - 1 := by linarith
                                     positivity)]
  have hA : E1 * E2 * (10 * ζ - 1) ≥ 9 * (ζ * E2 * E1) := by
    have : 10 * ζ - 1 ≥ 9 * ζ := by linarith
    have hp : 0 < E1 * E2 := by positivity
    nlinarith
  have hB : 1 - 10 * z ≥ 1 / 2 := by linarith
  have hC : E1 * E2 * (10 * ζ - 1) ≥ 27 / 5 := by nlinarith
  nlinarith

/-- derivative bound on the left interval -/
lemma deriv_bound_L {ζ : ℝ} (hζ0 : 3 / 5 ≤ ζ) (hζ1 : ζ ≤ 11 / 10) (hz : 2 / 5 ≤ rk ζ)
    (hG : 3 / 5 ≤ Gk ζ) : 2 ≤ |Gk' ζ| := by
  unfold Gk' ; unfold Gk at hG
  set z := rk ζ with hzdef
  set E1 := Real.exp (10 * (1 - z))
  set E2 := Real.exp (10 * (1 - ζ))
  have hE1 : 0 < E1 := Real.exp_pos _
  have hE2 : 0 < E2 := Real.exp_pos _
  have hzE : z = ζ * E2 := rfl
  have hGE : rk z = z * E1 := rfl
  rw [hGE, hzE] at hG
  rw [show (E1 * (1 - 10 * z)) * (E2 * (1 - 10 * ζ)) = E1 * E2 * (10 * z - 1) * (10 * ζ - 1)
    by ring, abs_of_pos (by have : 0 < 10 * z - 1 := by linarith
                            have : 0 < 10 * ζ - 1 := by linarith
                            positivity)]
  have hA : E1 * E2 * (10 * ζ - 1) ≥ (50 / 11) * (ζ * E2 * E1) := by
    have : 10 * ζ - 1 ≥ (50 / 11) * ζ := by linarith
    have hp : 0 < E1 * E2 := by positivity
    nlinarith
  have hB : 10 * z - 1 ≥ 3 := by linarith
  have hC : E1 * E2 * (10 * ζ - 1) ≥ 2 := by nlinarith
  nlinarith

lemma expR : ∀ x ∈ Icc (7 / 5 : ℝ) 3, ∀ y ∈ Icc (7 / 5 : ℝ) 3, Gk x ∈ Icc (3 / 5 : ℝ) 3 →
    Gk y ∈ Icc (3 / 5 : ℝ) 3 → 2 * |x - y| ≤ |Gk x - Gk y| := by
  have key : ∀ x ∈ Icc (7 / 5 : ℝ) 3, ∀ y ∈ Icc (7 / 5 : ℝ) 3, x < y →
      Gk y ∈ Icc (3 / 5 : ℝ) 3 → 2 * |x - y| ≤ |Gk x - Gk y| := by
    intro x hx y hy hxy hGy
    apply exp_of_deriv hxy
    intro ζ hζ
    have hR : ∀ w ∈ Icc (7 / 5 : ℝ) 3, w ∈ Ici (1 / 10 : ℝ) := fun w hw => by
      rw [mem_Ici]; linarith [hw.1]
    have hζI : ζ ∈ Icc (7 / 5 : ℝ) 3 := ⟨by linarith [hx.1, hζ.1], by linarith [hy.2, hζ.2]⟩
    have hz1 : rk ζ ≤ rk (7 / 5) :=
      rk_anti.antitoneOn (hR _ ⟨le_refl _, by norm_num⟩) (hR _ hζI) hζI.1
    have hz2 : rk y < rk ζ := rk_anti (hR _ hζI) (hR _ hy) hζ.2
    have hy0 : 0 < rk y := rk_pos (by linarith [hy.1])
    have hz : rk ζ ≤ 1 / 20 := hz1.trans rk_75.2
    have hGz : Gk y < Gk ζ := by
      unfold Gk
      exact rk_mono ⟨hy0.le, by linarith⟩ ⟨by linarith, by linarith⟩ hz2
    exact deriv_bound_R hζI.1 (by linarith) hz (by linarith [hGy.1])
  intro x hx y hy hGx hGy
  rcases lt_trichotomy x y with h | rfl | h
  · exact key x hx y hy h hGy
  · simp
  · rw [abs_sub_comm x, abs_sub_comm (Gk x)]; exact key y hy x hx h hGx

lemma expL : ∀ x ∈ Icc (3 / 5 : ℝ) (11 / 10), ∀ y ∈ Icc (3 / 5 : ℝ) (11 / 10),
    Gk x ∈ Icc (3 / 5 : ℝ) 3 → Gk y ∈ Icc (3 / 5 : ℝ) 3 → 2 * |x - y| ≤ |Gk x - Gk y| := by
  have key : ∀ x ∈ Icc (3 / 5 : ℝ) (11 / 10), ∀ y ∈ Icc (3 / 5 : ℝ) (11 / 10), x < y →
      Gk x ∈ Icc (3 / 5 : ℝ) 3 → 2 * |x - y| ≤ |Gk x - Gk y| := by
    intro x hx y hy hxy hGx
    apply exp_of_deriv hxy
    intro ζ hζ
    have hL : ∀ w ∈ Icc (3 / 5 : ℝ) (11 / 10), w ∈ Ici (1 / 10 : ℝ) := fun w hw => by
      rw [mem_Ici]; linarith [hw.1]
    have hζI : ζ ∈ Icc (3 / 5 : ℝ) (11 / 10) :=
      ⟨by linarith [hx.1, hζ.1], by linarith [hy.2, hζ.2]⟩
    have hz1 : rk (11 / 10) ≤ rk ζ :=
      rk_anti.antitoneOn (hL _ hζI) (hL _ ⟨by norm_num, le_refl _⟩) hζI.2
    have hz2 : rk ζ < rk x := rk_anti (hL _ hx) (hL _ hζI) hζ.1
    have hz : 2 / 5 ≤ rk ζ := rk_11.1.trans hz1
    have hGz : Gk x ≤ Gk ζ := by
      unfold Gk
      exact rk_anti.antitoneOn (show rk ζ ∈ Ici (1 / 10 : ℝ) by rw [mem_Ici]; linarith)
        (show rk x ∈ Ici (1 / 10 : ℝ) by rw [mem_Ici]; linarith) hz2.le
    exact deriv_bound_L hζI.1 hζI.2 hz (by linarith [hGx.1])
  intro x hx y hy hGx hGy
  rcases lt_trichotomy x y with h | rfl | h
  · exact key x hx y hy h hGx
  · simp
  · rw [abs_sub_comm x, abs_sub_comm (Gk x)]; exact key y hy x hx h hGy

end DVRicker

namespace DVAssemble

open DVHorseshoe DVRicker

lemma mem_scale {k a d z : ℝ} (hk : 0 < k) (hz : z ∈ Icc (k * a) (k * d)) : z / k ∈ Icc a d :=
  ⟨by rw [le_div_iff₀ hk]; linarith [hz.1], by rw [div_le_iff₀ hk]; linarith [hz.2]⟩

lemma mem_unscale {k a d w : ℝ} (hk : 0 < k) (hw : w ∈ Icc a d) : k * w ∈ Icc (k * a) (k * d) :=
  ⟨mul_le_mul_of_nonneg_left hw.1 hk.le, mul_le_mul_of_nonneg_left hw.2 hk.le⟩

lemma HS_scale {G : ℝ → ℝ} {a b c d μ k : ℝ} (H : HS G a b c d μ) (hk : 0 < k) :
    HS (fun m => k * G (m / k)) (k * a) (k * b) (k * c) (k * d) μ where
  hab := mul_le_mul_of_nonneg_left H.hab hk.le
  hbc := mul_lt_mul_of_pos_left H.hbc hk
  hcd := mul_le_mul_of_nonneg_left H.hcd hk.le
  cont := continuous_const.mul (H.cont.comp (continuous_id.div_const k))
  covA := by
    intro z hz
    obtain ⟨w, hw, hGw⟩ := H.covA (mem_scale hk hz)
    refine ⟨k * w, mem_unscale hk hw, ?_⟩
    simp only [mul_div_cancel_left₀ w hk.ne', hGw]; field_simp
  covB := by
    intro z hz
    obtain ⟨w, hw, hGw⟩ := H.covB (mem_scale hk hz)
    refine ⟨k * w, mem_unscale hk hw, ?_⟩
    simp only [mul_div_cancel_left₀ w hk.ne', hGw]; field_simp
  hμ := H.hμ
  expA := by
    intro x hx y hy hGx hGy
    have h1 := H.expA (x / k) (mem_scale hk hx) (y / k) (mem_scale hk hy)
      (by have := mem_scale hk hGx; rwa [mul_div_cancel_left₀ _ hk.ne'] at this)
      (by have := mem_scale hk hGy; rwa [mul_div_cancel_left₀ _ hk.ne'] at this)
    have e1 : |x - y| = k * |x / k - y / k| := by
      rw [← sub_div, abs_div, abs_of_pos hk]; field_simp
    have e2 : |k * G (x / k) - k * G (y / k)| = k * |G (x / k) - G (y / k)| := by
      rw [← mul_sub, abs_mul, abs_of_pos hk]
    rw [e1, e2]
    nlinarith [H.hμ]
  expB := by
    intro x hx y hy hGx hGy
    have h1 := H.expB (x / k) (mem_scale hk hx) (y / k) (mem_scale hk hy)
      (by have := mem_scale hk hGx; rwa [mul_div_cancel_left₀ _ hk.ne'] at this)
      (by have := mem_scale hk hGy; rwa [mul_div_cancel_left₀ _ hk.ne'] at this)
    have e1 : |x - y| = k * |x / k - y / k| := by
      rw [← sub_div, abs_div, abs_of_pos hk]; field_simp
    have e2 : |k * G (x / k) - k * G (y / k)| = k * |G (x / k) - G (y / k)| := by
      rw [← mul_sub, abs_mul, abs_of_pos hk]
    rw [e1, e2]
    nlinarith [H.hμ]

lemma HS_Gk : HS Gk (3 / 5) (11 / 10) (7 / 5) 3 2 where
  hab := by norm_num
  hbc := by norm_num
  hcd := by norm_num
  cont := Gk_continuous
  covA := covL
  covB := covR
  hμ := by norm_num
  expA := expL
  expB := expR

/-- the scaled Ricker map with growth rate 10 and carrying capacity `k` -/
noncomputable def Rk (k m : ℝ) : ℝ := m * Real.exp (10 * (1 - m / k))

lemma Rk_eq {k : ℝ} (hk : 0 < k) (m : ℝ) : Rk k m = k * rk (m / k) := by
  unfold Rk rk; field_simp

lemma Rk_continuous (k : ℝ) : Continuous (Rk k) := by unfold Rk; fun_prop

lemma RR_eq {k : ℝ} (hk : 0 < k) : (fun m => k * Gk (m / k)) = fun m => Rk k (Rk k m) := by
  funext m
  rw [Rk_eq hk, Rk_eq hk, mul_div_cancel_left₀ _ hk.ne']; rfl

lemma iter_congr {f g : ℝ → ℝ} {L : Set ℝ} (h : ∀ x ∈ L, f x = g x) (hm : MapsTo g L L) :
    ∀ n, ∀ x ∈ L, f^[n] x = g^[n] x := by
  intro n
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    rw [iterate_succ_apply, iterate_succ_apply, h x hx, ih _ (hm hx)]

lemma chaotic_congr {f g : ℝ → ℝ} {L : Set ℝ} (h : ∀ x ∈ L, f x = g x) (hm : MapsTo g L L)
    (hc : Devaney.Chaotic L g) : Devaney.Chaotic L f := by
  obtain ⟨⟨δ, hδ, hs⟩, htr, hper⟩ := hc
  refine ⟨⟨δ, hδ, fun x hx ε hε => ?_⟩, ?_, ?_⟩
  · obtain ⟨y, hy, hxy, n, hn⟩ := hs x hx ε hε
    exact ⟨y, hy, hxy, n, by rw [iter_congr h hm n x hx, iter_congr h hm n y hy]; exact hn⟩
  · intro U V hU hV h1 h2
    obtain ⟨k, hk, z, ⟨y, hyUL, rfl⟩, hzV⟩ := htr U V hU hV h1 h2
    exact ⟨k, hk, g^[k] y, ⟨y, hyUL, iter_congr h hm k y hyUL.2⟩, hzV⟩
  · refine hper.trans (closure_mono ?_)
    rintro x ⟨hx, n, hn, hxn⟩
    exact ⟨hx, n, hn, by rw [iter_congr h hm n x hx]; exact hxn⟩

end DVAssemble

open DVHorseshoe DVRicker DVAssemble ChaosAutobid

theorem solution (k : ℝ) (hk : 1 < k) :
    ∃ η : ℝ, 0 < η ∧
      (∀ m : ℝ, 0 < m →
        (instanceRicker k hk).toSystem.entropicStep η (fun _ => m) =
          fun _ => rickerDiag k hk η m) ∧
      ∃ Λ : Set ℝ, Λ.Nonempty ∧ IsCompact Λ ∧ Λ ⊆ Set.Ioi 0 ∧
        Set.MapsTo (rickerDiag k hk η) Λ Λ ∧ Devaney.Chaotic Λ (rickerDiag k hk η) := by
  have hk0 : 0 < k := by linarith
  refine ⟨10, by norm_num, fun m hm => ChaosAutobid.Diag.entropicStepRicker_diag k hk 10 m hm, ?_⟩
  have H : HS (fun m => Rk k (Rk k m)) (k * (3 / 5)) (k * (11 / 10)) (k * (7 / 5)) (k * 3) 2 := by
    rw [← RR_eq hk0]; exact HS_scale HS_Gk hk0
  set Lg := Lam (fun m => Rk k (Rk k m)) (k * (3 / 5)) (k * (11 / 10)) (k * (7 / 5)) (k * 3)
  obtain ⟨hc, hmap, hch⟩ := DVLift.lift_chaotic (Rk_continuous k) (fun x => rfl)
    (lam_compact H) (lam_mapsTo H) (lam_chaotic H)
  have hLpos : Lg ⊆ Ioi 0 := by
    intro x hx
    have h0 := union_subset H (hx 0)
    simp only [iterate_zero, id_eq] at h0
    exact lt_of_lt_of_le (by positivity) h0.1
  have hpos : Lg ∪ Rk k '' Lg ⊆ Ioi 0 := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hLpos hx
    · exact mul_pos (hLpos hy) (Real.exp_pos _)
  have heq : ∀ x ∈ Lg ∪ Rk k '' Lg, rickerDiag k hk 10 x = Rk k x := by
    intro x hx
    rw [ChaosAutobid.Diag.rickerDiag_eq k hk 10 x (hpos hx)]; rfl
  obtain ⟨x0, hx0⟩ := lam_nonempty H
  refine ⟨Lg ∪ Rk k '' Lg, ⟨x0, Or.inl hx0⟩, hc, hpos, ?_, chaotic_congr heq hmap hch⟩
  intro x hx; rw [heq x hx]; exact hmap hx
