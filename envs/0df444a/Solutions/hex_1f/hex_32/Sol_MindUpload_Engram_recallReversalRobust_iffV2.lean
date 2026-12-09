-- Prove2me | solution 1 for MindUpload.Engram.recallReversalRobust_iffV2
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T07:23:28.54142+00:00
-- url     : https://prove2.me/submissions/05f53f3f-0d2f-4a95-8b78-4b79c94daa5d

import Definitions.hex_d2.hex_82.Def_MindUpload_Engram_DirectedCohorts
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

open MindUpload.Engram

private lemma drop_ge (c : DirectedCohorts) (k r a : ℕ)
    (hr : r ≤ c.leaderCap) (ha : a ≤ c.trailerCap) (hsum : r + a ≤ k) :
    a * c.nLeader + r * c.nTrailer ≤
      budgetDrop k c.leaderCap c.trailerCap c.nTrailer c.nLeader := by
  unfold budgetDrop
  by_cases hle : c.nLeader ≤ c.nTrailer
  · rw [if_pos hle]
    set m := min c.leaderCap k with hm_def
    set s := min c.trailerCap (k - m) with hs_def
    have hrk : r ≤ k := le_trans (Nat.le_add_right r a) hsum
    have hr_m : r ≤ m := le_min hr hrk
    have hcommM : c.nTrailer * m = m * c.nTrailer := Nat.mul_comm _ _
    have hcommS : c.nLeader * s = s * c.nLeader := Nat.mul_comm _ _
    by_cases has : a ≤ s
    · have h1 : a * c.nLeader ≤ s * c.nLeader := Nat.mul_le_mul_right _ has
      have h2 : r * c.nTrailer ≤ m * c.nTrailer := Nat.mul_le_mul_right _ hr_m
      omega
    · push_neg at has
      have hs_eq : s = k - m := by
        rcases min_choice c.trailerCap (k - m) with hmin | hmin
        · exfalso
          have hseq : s = c.trailerCap := by rw [hs_def]; exact hmin
          omega
        · rw [hs_def]; exact hmin
      have hm_le_k : m ≤ k := min_le_right _ _
      have hdiff_le : a - s ≤ m - r := by omega
      have step1 : (a - s) * c.nLeader ≤ (a - s) * c.nTrailer :=
        Nat.mul_le_mul_left _ hle
      have step2 : (a - s) * c.nTrailer ≤ (m - r) * c.nTrailer :=
        Nat.mul_le_mul_right _ hdiff_le
      have hle2 : (a - s) * c.nLeader ≤ (m - r) * c.nTrailer := le_trans step1 step2
      have hdecompA : a * c.nLeader = s * c.nLeader + (a - s) * c.nLeader := by
        have h1 : s + (a - s) = a := Nat.add_sub_cancel' (le_of_lt has)
        calc a * c.nLeader = (s + (a - s)) * c.nLeader := by rw [h1]
          _ = s * c.nLeader + (a - s) * c.nLeader := Nat.add_mul _ _ _
      have hdecompM : m * c.nTrailer = r * c.nTrailer + (m - r) * c.nTrailer := by
        have h1 : r + (m - r) = m := Nat.add_sub_cancel' hr_m
        calc m * c.nTrailer = (r + (m - r)) * c.nTrailer := by rw [h1]
          _ = r * c.nTrailer + (m - r) * c.nTrailer := Nat.add_mul _ _ _
      omega
  · rw [if_neg hle]
    have hle' : c.nTrailer ≤ c.nLeader := le_of_not_ge (by omega : ¬ c.nLeader ≤ c.nTrailer)
    set m := min c.trailerCap k with hm_def
    set s := min c.leaderCap (k - m) with hs_def
    have hak : a ≤ k := le_trans (Nat.le_add_left a r) hsum
    have ha_m : a ≤ m := le_min ha hak
    have hcommM : c.nLeader * m = m * c.nLeader := Nat.mul_comm _ _
    have hcommS : c.nTrailer * s = s * c.nTrailer := Nat.mul_comm _ _
    by_cases hrs : r ≤ s
    · have h1 : r * c.nTrailer ≤ s * c.nTrailer := Nat.mul_le_mul_right _ hrs
      have h2 : a * c.nLeader ≤ m * c.nLeader := Nat.mul_le_mul_right _ ha_m
      omega
    · push_neg at hrs
      have hs_eq : s = k - m := by
        rcases min_choice c.leaderCap (k - m) with hmin | hmin
        · exfalso
          have hseq : s = c.leaderCap := by rw [hs_def]; exact hmin
          omega
        · rw [hs_def]; exact hmin
      have hm_le_k : m ≤ k := min_le_right _ _
      have hdiff_le : r - s ≤ m - a := by omega
      have step1 : (r - s) * c.nTrailer ≤ (r - s) * c.nLeader :=
        Nat.mul_le_mul_left _ hle'
      have step2 : (r - s) * c.nLeader ≤ (m - a) * c.nLeader :=
        Nat.mul_le_mul_right _ hdiff_le
      have hle2 : (r - s) * c.nTrailer ≤ (m - a) * c.nLeader := le_trans step1 step2
      have hdecompR : r * c.nTrailer = s * c.nTrailer + (r - s) * c.nTrailer := by
        have h1 : s + (r - s) = r := Nat.add_sub_cancel' (le_of_lt hrs)
        calc r * c.nTrailer = (s + (r - s)) * c.nTrailer := by rw [h1]
          _ = s * c.nTrailer + (r - s) * c.nTrailer := Nat.add_mul _ _ _
      have hdecompM : m * c.nLeader = a * c.nLeader + (m - a) * c.nLeader := by
        have h1 : a + (m - a) = m := Nat.add_sub_cancel' ha_m
        calc m * c.nLeader = (a + (m - a)) * c.nLeader := by rw [h1]
          _ = a * c.nLeader + (m - a) * c.nLeader := Nat.add_mul _ _ _
      omega

private lemma alloc_exists (c : DirectedCohorts) (k : ℕ) :
    ∃ r a : ℕ, r ≤ c.leaderCap ∧ a ≤ c.trailerCap ∧ r + a ≤ k ∧
      a * c.nLeader + r * c.nTrailer =
        budgetDrop k c.leaderCap c.trailerCap c.nTrailer c.nLeader := by
  by_cases hle : c.nLeader ≤ c.nTrailer
  · refine ⟨min c.leaderCap k, min c.trailerCap (k - min c.leaderCap k),
      min_le_left _ _, min_le_left _ _, ?_, ?_⟩
    · have h1 : min c.trailerCap (k - min c.leaderCap k) ≤ k - min c.leaderCap k :=
        min_le_right _ _
      have h2 : min c.leaderCap k ≤ k := min_le_right _ _
      omega
    · unfold budgetDrop
      rw [if_pos hle]
      ring
  · refine ⟨min c.leaderCap (k - min c.trailerCap k), min c.trailerCap k, ?_, ?_, ?_, ?_⟩
    · exact min_le_left _ _
    · exact min_le_left _ _
    · have h1 : min c.leaderCap (k - min c.trailerCap k) ≤ k - min c.trailerCap k :=
        min_le_right _ _
      have h2 : min c.trailerCap k ≤ k := min_le_right _ _
      omega
    · unfold budgetDrop
      rw [if_neg hle]
      ring

private lemma lead_iff (c : DirectedCohorts) (r a : ℕ) (hr : r ≤ c.leaderRecall) :
    c.lead r a ↔
      c.trailerRecall * c.nLeader + (a * c.nLeader + r * c.nTrailer) <
        c.leaderRecall * c.nTrailer := by
  have e1 : (c.trailerRecall + a) * c.nLeader =
      c.trailerRecall * c.nLeader + a * c.nLeader := Nat.add_mul _ _ _
  have e2 : (c.leaderRecall - r) * c.nTrailer =
      c.leaderRecall * c.nTrailer - r * c.nTrailer := Nat.sub_mul _ _ _
  have hle : r * c.nTrailer ≤ c.leaderRecall * c.nTrailer :=
    Nat.mul_le_mul_right _ hr
  unfold DirectedCohorts.lead
  rw [e1, e2]
  constructor <;> intro h <;> omega

theorem solution (early late : DirectedCohorts) (k : ℕ) :
    (∀ eRem eAdd lRem lAdd : ℕ, eRem ≤ early.leaderCap → eAdd ≤ early.trailerCap →
      lRem ≤ late.leaderCap → lAdd ≤ late.trailerCap → eRem + eAdd + lRem + lAdd ≤ k →
      early.lead eRem eAdd ∧ late.lead lRem lAdd) ↔
    early.robustTest k ∧ late.robustTest k := by
  constructor
  · intro h
    constructor
    · obtain ⟨er, ea, her, hea, hsum, heq⟩ := alloc_exists early k
      have hlead := (h er ea 0 0 her hea (Nat.zero_le _) (Nat.zero_le _) (by omega)).1
      have hrleader : er ≤ early.leaderRecall := le_trans her early.leaderCapValid
      have hineq := (lead_iff early er ea hrleader).mp hlead
      unfold DirectedCohorts.robustTest
      omega
    · obtain ⟨lr, la, hlr, hla, hsum, heq⟩ := alloc_exists late k
      have hlead := (h 0 0 lr la (Nat.zero_le _) (Nat.zero_le _) hlr hla (by omega)).2
      have hrleader : lr ≤ late.leaderRecall := le_trans hlr late.leaderCapValid
      have hineq := (lead_iff late lr la hrleader).mp hlead
      unfold DirectedCohorts.robustTest
      omega
  · intro h eRem eAdd lRem lAdd her hea hlr hla hsum
    obtain ⟨he, hl⟩ := h
    constructor
    · have hge := drop_ge early k eRem eAdd her hea (by omega)
      unfold DirectedCohorts.robustTest at he
      have hineq : early.trailerRecall * early.nLeader +
          (eAdd * early.nLeader + eRem * early.nTrailer) <
          early.leaderRecall * early.nTrailer := by omega
      have hrleader : eRem ≤ early.leaderRecall := le_trans her early.leaderCapValid
      exact (lead_iff early eRem eAdd hrleader).mpr hineq
    · have hge := drop_ge late k lRem lAdd hlr hla (by omega)
      unfold DirectedCohorts.robustTest at hl
      have hineq : late.trailerRecall * late.nLeader +
          (lAdd * late.nLeader + lRem * late.nTrailer) <
          late.leaderRecall * late.nTrailer := by omega
      have hrleader : lRem ≤ late.leaderRecall := le_trans hlr late.leaderCapValid
      exact (lead_iff late lRem lAdd hrleader).mpr hineq
