-- Prove2me | solution 1 for BoundedRandDistortion.lemma_6_4_pruned_distortion
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:15:39.34422+00:00
-- url     : https://prove2.me/submissions/eb6da606-625c-4027-9426-6bc81f861fb9

import Definitions.hex_29.hex_5a.Def_BoundedRandDistortion_IsRepApxPrunedLottery
import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost
import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam
import Theorems.hex_d0.hex_bc.Thm_BoundedRandDistortion_lemma_6_3_regular_distortion
import Theorems.hex_8e.hex_4f.Thm_BoundedRandDistortion_claim_A_1_least_lambda

open BoundedRandDistortion

private theorem restriction_cost {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (θ : ℝ) (hθ0 : 1 / 2 < θ) (hθ1 : θ < 1)
    (k : ℕ) (hk : 7 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc : 1 / ((k : ℝ) + 1) + ε ≤ 2 / (k : ℝ))
    (D : C → ℝ) (hD : IsRepApxPrunedLottery E ε k θ D)
    (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d) (hcd : IsConsistent E d)
    (b : ℝ) (hs : ∀ S : Finset C, IsQuasiKernel (majorityDigraph E θ) S →
      ∃ j ∈ S, socialCost d j ≤ b) :
    expectedCost d D ≤ (1 + 2 * lam θ k ε) * b := by
  classical
  obtain ⟨S, hS, q, hq, rfl⟩ := hD
  have hreg : IsRegular (E.restrict S) θ := by
    intro a b
    by_cases hab : a = b
    · subst b
      simpa [sPair] using hθ0
    have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    have hlt : sPair E a.val b.val < θ := by
      by_contra! h
      exact hS.1 _ a.property _ b.property ⟨hne, h⟩
    rw [sPair, if_neg hne] at hlt
    rw [sPair, if_neg hab]
    exact hlt
  have hl := (claim_A_1_least_lambda θ ε k hθ0 hθ1 hε0 hε1 hk hc).1
  have hbound := (lemma_6_3_regular_distortion (E.restrict S) θ hreg hθ1.le k hk ε hε0 hε1 hc q hq).1 _ hl
  let e : V ⊕ S → V ⊕ C := Sum.map id Subtype.val
  let d' := fun a b => d (e a) (e b)
  have hd' : IsPseudometric d' :=
    ⟨fun a b => hd.1 _ _, fun a => hd.2.1 _, fun a b => hd.2.2.1 _ _,
      fun a b c => hd.2.2.2 _ _ _⟩
  have hcd' : IsConsistent (E.restrict S) d' := fun v a b h => hcd v a.val b.val h
  have hcost : expectedCost d (pushLottery S q) = expectedCost d' q := by
    unfold expectedCost
    calc
      _ = ∑ j ∈ S, pushLottery S q j * socialCost d j := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [pushLottery, hj])
      _ = ∑ j : S, pushLottery S q j.val * socialCost d j.val :=
        (Finset.sum_coe_sort S (fun j => pushLottery S q j * socialCost d j)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [pushLottery, dif_pos j.property]
        rfl
  obtain ⟨j, hj, hjb⟩ := hs S hS
  rw [hcost]
  apply (hbound d' hd' hcd' ⟨j, hj⟩).trans
  have hnn : 0 ≤ lam θ k ε := hl.1
  exact mul_le_mul_of_nonneg_left hjb (by positivity)

private theorem path_bound {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (θ : ℝ) (hθ : 0 < θ)
    (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d)
    (i j k : C) (A B : V → Prop) (ha : θ ≤ voterFrac V A) (hb : θ ≤ voterFrac V B)
    (ha' : ∀ v, A v → d (.inr j) (.inl v) ≤ d (.inr k) (.inl v))
    (hb' : ∀ v, B v → d (.inr k) (.inl v) ≤ d (.inr i) (.inl v)) :
    socialCost d j ≤ (4 / θ - 3) * socialCost d i := by
  classical
  let x := d (.inr k) (.inr i)
  let y := d (.inr j) (.inr i)
  let u := min x y
  let w (P : V → Prop) (v : V) : ℝ := if P v then 1 else 0
  have hw (P : V → Prop) : (∑ v, w P v) / Fintype.card V = voterFrac V P := by
    unfold w voterFrac
    rw [Finset.sum_boole]
  have hx : 0 ≤ x := hd.1 _ _
  have hy : 0 ≤ y := hd.1 _ _
  have hu : 0 ≤ u := le_min hx hy
  have huy : u ≤ y := min_le_right _ _
  have hθ1 : θ ≤ 1 := by
    refine ha.trans ?_
    unfold voterFrac
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Finset.card_le_univ _
  have pt (v : V) :
      (y - u) * w A v + u * w B v ≤ 2 * d (.inr i) (.inl v) ∧
      d (.inr j) (.inl v) - d (.inr i) (.inl v) ≤ y * (2 - w A v - w B v) := by
    have ti := hd.2.2.2 (.inr j) (.inr i) (.inl v)
    have tj := hd.2.2.2 (.inr j) (.inl v) (.inr i)
    have tk := hd.2.2.2 (.inr k) (.inl v) (.inr i)
    have tl := hd.2.2.2 (.inr k) (.inr i) (.inl v)
    rw [hd.2.2.1 (.inl v) (.inr i)] at tj tk
    have hi := hd.1 (.inr i) (.inl v)
    change d (.inr j) (.inl v) ≤ y + _ at ti
    change y ≤ _ at tj
    change x ≤ _ at tk
    change d (.inr k) (.inl v) ≤ x + _ at tl
    by_cases hA : A v
    · have a := ha' v hA
      simp only [w, if_pos hA]
      by_cases hB : B v
      · have b := hb' v hB
        simp only [w, if_pos hB]
        constructor <;> linarith
      · simp only [w, if_neg hB]
        rcases le_total x y with he | he
        · rw [show u = x from min_eq_left he]
          constructor <;> linarith
        · rw [show u = y from min_eq_right he]
          constructor <;> linarith
    · by_cases hB : B v
      · have b := hb' v hB
        have hux : u ≤ x := min_le_left _ _
        simp only [w, if_neg hA, if_pos hB]
        constructor <;> linarith
      · simp only [w, if_neg hA, if_neg hB]
        constructor <;> linarith
  have hN : 0 < (Fintype.card V : ℝ) := by positivity
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun v _ => (pt v).1)
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun v _ => (pt v).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have h1' := div_le_div_of_nonneg_right h1 hN.le
  have h2' := div_le_div_of_nonneg_right h2 hN.le
  rw [add_div, mul_div_assoc, mul_div_assoc u, mul_div_assoc 2, hw, hw] at h1'
  rw [sub_div, mul_div_assoc, sub_div, sub_div, mul_div_cancel_left₀ _ hN.ne', hw, hw] at h2'
  have ht : θ * y ≤ 2 * socialCost d i := by
    unfold socialCost
    nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr huy), mul_le_mul_of_nonneg_left hb hu]
  have hcost : socialCost d j - socialCost d i ≤ y * (2 - θ - θ) := by
    exact h2'.trans (mul_le_mul_of_nonneg_left (by linarith) hy)
  rw [sub_mul, div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ hθ]
  nlinarith [mul_le_mul_of_nonneg_right hcost hθ.le, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hθ1)]

theorem solution (θ : ℝ) (hθ0 : 1 / 2 < θ) (hθ1 : θ < 1)
    (k : ℕ) (hk : 7 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc : 1 / ((k : ℝ) + 1) + ε ≤ 2 / (k : ℝ))
    {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] (E : Election V C) (D : C → ℝ)
    (hD : IsRepApxPrunedLottery E ε k θ D) :
    LotteryDistortionAtMost E D ((1 + 2 * lam θ k ε) * (4 / θ - 3)) := by
  intro d hd hcd i
  rw [mul_assoc]
  apply restriction_cost E θ hθ0 hθ1 k hk ε hε0 hε1 hc D hD d hd hcd
  intro S hS
  have hθ : 0 < θ := by linarith
  by_cases hi : i ∈ S
  · refine ⟨i, hi, ?_⟩
    have hn : 0 ≤ socialCost d i :=
      div_nonneg (Finset.sum_nonneg (fun v _ => hd.1 _ _)) (by positivity)
    exact le_mul_of_one_le_left hn (by
      rw [le_sub_iff_add_le, le_div_iff₀ hθ]
      linarith)
  obtain ⟨j, hj, hpath⟩ := hS.2 i hi
  refine ⟨j, hj, ?_⟩
  rcases hpath with he | ⟨w, hjw, hwi⟩
  · have h := he.2
    rw [sPair, if_neg he.1] at h
    exact path_bound E θ hθ d hd i j i _ _ h h
      (fun v hv => hcd v j i hv) (fun v _ => le_rfl)
  · have ha := hjw.2
    have hb := hwi.2
    rw [sPair, if_neg hjw.1] at ha
    rw [sPair, if_neg hwi.1] at hb
    exact path_bound E θ hθ d hd i j w _ _ ha hb (fun v hv => hcd v j w hv) (fun v hv => hcd v w i hv)
