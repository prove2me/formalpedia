-- Prove2me | solution 1 for NudgeCongestion.safety_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:08:06.194976+00:00
-- url     : https://prove2.me/submissions/8dc30821-8f31-4603-bf53-4f8983668d14

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_52.hex_36.Def_NudgeCongestion_MatchModel

namespace NudgeCongestion
namespace ExpAux

open Finset

theorem summable_toReal {Ω : Type*} (p : PMF Ω) : Summable (fun ω => (p ω).toReal) :=
  ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)

theorem summable_mul {Ω : Type*} (p : PMF Ω) (f : Ω → ℝ) (B : ℝ) (hB : ∀ ω, |f ω| ≤ B) :
    Summable (fun ω => (p ω).toReal * f ω) := by
  refine Summable.of_norm_bounded ((summable_toReal p).mul_right B) fun ω => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hB ω) ENNReal.toReal_nonneg

theorem expect_mono {Ω : Type*} (p : PMF Ω) (f g : Ω → ℝ) (Bf Bg : ℝ)
    (hf : ∀ ω, |f ω| ≤ Bf) (hg : ∀ ω, |g ω| ≤ Bg) (h : ∀ ω, p ω ≠ 0 → f ω ≤ g ω) :
    expect p f ≤ expect p g := by
  unfold expect
  refine Summable.tsum_le_tsum (fun ω => ?_) (summable_mul p f Bf hf) (summable_mul p g Bg hg)
  by_cases h0 : p ω = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (h ω h0) ENNReal.toReal_nonneg

theorem expect_nonneg {Ω : Type*} (p : PMF Ω) (f : Ω → ℝ) (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ expect p f :=
  tsum_nonneg fun ω => mul_nonneg ENNReal.toReal_nonneg (h ω)

theorem expect_finsetSum {Ω ι : Type*} (p : PMF Ω) (s : Finset ι) (f : ι → Ω → ℝ) (B : ℝ)
    (hB : ∀ i ω, |f i ω| ≤ B) :
    expect p (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, expect p (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Summable.tsum_finsetSum fun i _ => summable_mul p (f i) B (hB i)

theorem abs_natCast_le {Ω : Type*} (f : Ω → ℕ) (N : ℕ) (h : ∀ ω, f ω ≤ N) :
    ∀ ω, |((f ω : ℕ) : ℝ)| ≤ N := fun ω => by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h ω

end ExpAux
end NudgeCongestion

namespace NudgeCongestion

open Finset

theorem adopt_card_eq {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (M : MatchModel S J) (X : Finset (S × J)) :
    expect (M.law X) (fun ω => ∑ i : S, (if ω.adopted i = true then (1:ℝ) else 0)) =
      ∑ i : S, prob (M.law X) (fun ω => ω.adopted i = true) := by
  rw [ExpAux.expect_finsetSum _ _ _ 1]
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold prob; congr 1; funext ω; split_ifs <;> rfl
  · intro i ω; split_ifs <;> simp

theorem matchesZ_le_adopt {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (q : ℕ → ℝ) (M : MatchModel S J) (hA1 : Assumption1 Z q M)
    (X : Finset (S × J)) (hXZ : X ⊆ Z) (ω : Outcome S J) (hω : M.law X ω ≠ 0) :
    (matchesZ Z ω : ℝ) ≤ ∑ i : S, (if ω.adopted i = true then (1:ℝ) else 0) := by
  classical
  have h2 := (hA1.2.2.2 X hXZ).2 ω hω
  have : matchesZ Z ω ≤ (univ.filter (fun i : S => ω.adopted i = true)).card := by
    unfold matchesZ
    convert Finset.card_le_card (s := univ.filter (fun i : S => ∃ j, ω.matched i = some j ∧ (i, j) ∈ Z))
      (t := univ.filter (fun i : S => ω.adopted i = true)) ?_
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨j, hj, hjZ⟩ := hi
    by_contra hna
    have hf : ω.adopted i = false := by simpa using hna
    exact (h2 i).2 hf j (M.matched_listed X ω hω i j hj) hjZ
  calc (matchesZ Z ω : ℝ) ≤ ((univ.filter (fun i : S => ω.adopted i = true)).card : ℝ) := by
        exact_mod_cast this
    _ = ∑ i : S, (if ω.adopted i = true then (1:ℝ) else 0) := by
        rw [Finset.card_filter]; push_cast; rfl

theorem matchesZ_le_card {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (ω : Outcome S J) : matchesZ Z ω ≤ Fintype.card S := by
  classical
  unfold matchesZ; convert Finset.card_filter_le _ _; rfl

theorem idxOf_head {J : Type*} [DecidableEq J] (l : List J) (a : J) (h : l.head? = some a) :
    l.idxOf a = 0 := by
  cases l with
  | nil => simp at h
  | cons b t => simp at h; subst h; exact List.idxOf_cons_self

theorem adopt_le_app {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (q : ℕ → ℝ) (M : MatchModel S J) (hA1 : Assumption1 Z q M)
    (X : Finset (S × J)) (hXZ : X ⊆ Z) (ω : Outcome S J) (hω : M.law X ω ≠ 0) :
    (univ.filter (fun i : S => ω.adopted i = true)).card ≤
      ∑ j ∈ elig Z, nudgedApplicants X ω j := by
  classical
  have h2 := (hA1.2.2.2 X hXZ).2 ω hω
  unfold nudgedApplicants
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with ha
  · obtain ⟨j0, hj0X, hhead⟩ := (h2 i).1 ha
    have hj0P : j0 ∈ elig Z := by
      unfold elig; exact Finset.mem_image.2 ⟨(i, j0), hXZ hj0X, rfl⟩
    have hFA : FunctionallyApplies ω i j0 := by
      refine ⟨List.mem_of_head? hhead, fun j' _ hra => ?_⟩
      have := hra.2.2; rw [idxOf_head _ _ hhead] at this; omega
    calc 1 = (if (i, j0) ∈ X ∧ FunctionallyApplies ω i j0 then 1 else 0) := by
          rw [if_pos ⟨hj0X, hFA⟩]
      _ ≤ _ := Finset.single_le_sum (f := fun j => if (i, j) ∈ X ∧ FunctionallyApplies ω i j
            then 1 else 0) (fun _ _ => Nat.zero_le _) hj0P
  · exact Nat.zero_le _

theorem adm_le_matches {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (X : Finset (S × J)) (hXZ : X ⊆ Z) (ω : Outcome S J) :
    ∑ j ∈ elig Z, nudgedAdmitted X ω j ≤ matchesZ Z ω := by
  classical
  unfold nudgedAdmitted matchesZ
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases hm : ω.matched i with _ | j0
  · simp
  · rw [Finset.sum_eq_single j0]
    · split_ifs with h1 h2
      · exact le_refl _
      · exact absurd ⟨j0, rfl, hXZ h1.1⟩ h2
      · exact Nat.zero_le _
      · exact le_refl _
    · intro j _ hj; rw [if_neg]; rintro ⟨_, _, h⟩; exact hj (Option.some_injective _ h).symm
    · intro _; rw [if_neg]; rintro ⟨h, _⟩; exact ‹j0 ∉ elig Z› (Finset.mem_image.2 ⟨_, hXZ h, rfl⟩)

theorem app_le {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (X : Finset (S × J)) (ω : Outcome S J) (j : J) : nudgedApplicants X ω j ≤ Fintype.card S := by
  classical
  unfold nudgedApplicants; convert Finset.card_filter_le _ _; rfl

theorem adm_le {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (X : Finset (S × J)) (ω : Outcome S J) (j : J) : nudgedAdmitted X ω j ≤ Fintype.card S := by
  classical
  unfold nudgedAdmitted; convert Finset.card_filter_le _ _; rfl

end NudgeCongestion

open NudgeCongestion Finset in
theorem solution {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S]
    [DecidableEq J] (Z : Finset (S × J)) (q : ℕ → ℝ) (M : MatchModel S J) (L : ℝ)
    (hA1 : Assumption1 Z q M) (X : Finset (S × J)) (hXZ : X ⊆ Z)
    (hsafe : IsSafeAlloc Z (expectationOracle M L) X) :
    L * ∑ i : S, q (numNudges X i) ≤ expectedMatches M Z X := by
  classical
  have h1 := (hA1.2.2.2 X hXZ).1
  have hq : ∀ n, 0 ≤ q n := fun n => hA1.1 ▸ hA1.2.1 (Nat.zero_le n)
  have hE0 : 0 ≤ expectedMatches M Z X :=
    ExpAux.expect_nonneg _ _ fun ω => Nat.cast_nonneg _
  rcases lt_or_ge L 0 with hL | hL
  · have : 0 ≤ ∑ i : S, q (numNudges X i) := Finset.sum_nonneg fun i _ => hq _
    nlinarith
  have hsum : ∑ i : S, q (numNudges X i) =
      expect (M.law X) (fun ω => ∑ i : S, (if ω.adopted i = true then (1:ℝ) else 0)) := by
    rw [adopt_card_eq]; exact (Finset.sum_congr rfl fun i _ => h1 i).symm
  set N := Fintype.card S
  set P := elig Z
  have hboundA : ∀ ω : Outcome S J,
      |∑ i : S, (if ω.adopted i = true then (1:ℝ) else 0)| ≤ N := by
    intro ω
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)]
    calc ∑ i : S, (if ω.adopted i = true then (1:ℝ) else 0) ≤ ∑ _i : S, (1:ℝ) :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = N := by simp [N]
  have hsumA : ∀ ω : Outcome S J, |∑ j ∈ P, (nudgedApplicants X ω j : ℝ)| ≤ (P.card * N : ℕ) := by
    intro ω
    have := ExpAux.abs_natCast_le (fun ω => ∑ j ∈ P, nudgedApplicants X ω j) (P.card * N)
      (fun ω => by
        calc ∑ j ∈ P, nudgedApplicants X ω j ≤ ∑ _j ∈ P, N := Finset.sum_le_sum fun j _ => app_le X ω j
          _ = P.card * N := by simp) ω
    simpa using this
  have hsumM : ∀ ω : Outcome S J, |∑ j ∈ P, (nudgedAdmitted X ω j : ℝ)| ≤ (P.card * N : ℕ) := by
    intro ω
    have := ExpAux.abs_natCast_le (fun ω => ∑ j ∈ P, nudgedAdmitted X ω j) (P.card * N)
      (fun ω => by
        calc ∑ j ∈ P, nudgedAdmitted X ω j ≤ ∑ _j ∈ P, N := Finset.sum_le_sum fun j _ => adm_le X ω j
          _ = P.card * N := by simp) ω
    simpa using this
  have step1 : ∑ i : S, q (numNudges X i) ≤
      ∑ j ∈ P, expect (M.law X) (fun ω => (nudgedApplicants X ω j : ℝ)) := by
    rw [hsum, ← ExpAux.expect_finsetSum _ _ _ N (fun j ω => ExpAux.abs_natCast_le _ _ (fun ω => app_le X ω j) ω)]
    refine ExpAux.expect_mono _ _ _ _ _ hboundA hsumA fun ω hω => ?_
    have := adopt_le_app Z q M hA1 X hXZ ω hω
    calc ∑ i : S, (if ω.adopted i = true then (1:ℝ) else 0)
        = ((univ.filter (fun i : S => ω.adopted i = true)).card : ℝ) := by
          rw [Finset.card_filter]; push_cast; rfl
      _ ≤ _ := by exact_mod_cast this
  have step2 : ∀ j ∈ P, L * expect (M.law X) (fun ω => (nudgedApplicants X ω j : ℝ)) ≤
      expect (M.law X) (fun ω => (nudgedAdmitted X ω j : ℝ)) := by
    intro j hj
    have h := hsafe j hj
    simp only [expectationOracle, decide_eq_true_eq] at h
    exact h.2
  have step3 : ∑ j ∈ P, expect (M.law X) (fun ω => (nudgedAdmitted X ω j : ℝ)) ≤
      expectedMatches M Z X := by
    rw [← ExpAux.expect_finsetSum _ _ _ N (fun j ω => ExpAux.abs_natCast_le _ _ (fun ω => adm_le X ω j) ω)]
    unfold expectedMatches
    refine ExpAux.expect_mono _ _ _ _ _ hsumM (ExpAux.abs_natCast_le _ _ (matchesZ_le_card Z))
      fun ω _ => ?_
    have := adm_le_matches Z X hXZ ω
    exact_mod_cast this
  calc L * ∑ i : S, q (numNudges X i)
      ≤ L * ∑ j ∈ P, expect (M.law X) (fun ω => (nudgedApplicants X ω j : ℝ)) :=
        mul_le_mul_of_nonneg_left step1 hL
    _ = ∑ j ∈ P, L * expect (M.law X) (fun ω => (nudgedApplicants X ω j : ℝ)) := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ P, expect (M.law X) (fun ω => (nudgedAdmitted X ω j : ℝ)) := Finset.sum_le_sum step2
    _ ≤ _ := step3
