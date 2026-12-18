-- Prove2me | solution 1 for NudgeCongestion.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:21:33.597479+00:00
-- url     : https://prove2.me/submissions/f45c881c-8962-4067-a3c4-0411aae9ce0b

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_fe.hex_b6.Def_NudgeCongestion_NudgeCapComputation

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace NudgeCongestion
namespace T33Aux

open Finset

theorem bs_spec (p : ℕ → Bool) (hanti : ∀ a b, a ≤ b → p b = true → p a = true) :
    ∀ n lo hi, hi - lo = n → lo ≤ hi → p lo = true →
      lo ≤ (binarySearch p lo hi).1 ∧ (binarySearch p lo hi).1 ≤ hi ∧
      p (binarySearch p lo hi).1 = true ∧
      ∀ c, c ≤ hi → p c = true → c ≤ (binarySearch p lo hi).1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lo hi hn hle hlo
  rw [binarySearch]
  split_ifs with hlt hmid
  · obtain ⟨h1, h2, h3, h4⟩ := ih (hi - (lo + hi + 1) / 2) (by omega) ((lo + hi + 1) / 2) hi rfl
      (by omega) hmid
    exact ⟨by omega, h2, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ih ((lo + hi + 1) / 2 - 1 - lo) (by omega) lo ((lo + hi + 1) / 2 - 1)
      rfl (by omega) hlo
    refine ⟨h1, by omega, h3, fun c hc hpc => ?_⟩
    by_cases hcm : c ≤ (lo + hi + 1) / 2 - 1
    · exact h4 c hcm hpc
    · exfalso; apply hmid; exact hanti _ c (by omega) hpc
  · refine ⟨le_rfl, hle, hlo, fun c hc _ => by simp; omega⟩

theorem bs_count (p : ℕ → Bool) : ∀ k lo hi, hi - lo < 2 ^ k → (binarySearch p lo hi).2 ≤ k := by
  intro k
  induction k with
  | zero =>
    intro lo hi h
    rw [binarySearch]; rw [dif_neg (by simp at h; omega)]
  | succ k ih =>
    intro lo hi h
    rw [pow_succ] at h
    rw [binarySearch]
    split_ifs with hlt hmid
    · have := ih ((lo + hi + 1) / 2) hi (by omega); simp only; omega
    · have := ih lo ((lo + hi + 1) / 2 - 1) (by omega); simp only; omega
    · simp

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

theorem CNA_congr (Z : Finset (S × J)) (C C' : J → ℕ) (u : ℕ → ℝ) (tb : TieBreak S J)
    (h : ∀ j ∈ elig Z, C j = C' j) : CNA Z C u tb = CNA Z C' u tb := by
  have hfe : IsFeasible Z C = IsFeasible Z C' := by
    funext X; apply propext; unfold IsFeasible
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => (h j hj) ▸ h2 j hj⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => (h j hj).symm ▸ h2 j hj⟩
  have hopt : IsCNAOpt Z C u = IsCNAOpt Z C' u := by
    funext X; unfold IsCNAOpt; rw [hfe]
  have hset : feasibleSet Z C = feasibleSet Z C' := by unfold feasibleSet; rw [hfe]
  have hcs : cnaSet Z C u = cnaSet Z C' u := by
    ext X; unfold cnaSet; simp only [Finset.mem_filter, hset, hopt]
  unfold CNA; simp only [hcs]

theorem CNA_feasible (Z : Finset (S × J)) (C : J → ℕ) (u : ℕ → ℝ) (tb : TieBreak S J) :
    IsFeasible Z C (CNA Z C u tb) := by
  classical
  unfold CNA
  split_ifs with h
  · have hm := (Classical.choose_spec ((cnaSet Z C u).exists_min_image tb.rank h)).1
    unfold cnaSet at hm
    exact (Finset.mem_filter.1 hm).2.1
  · exact ⟨Finset.empty_subset _, fun j _ => by unfold load; simp⟩

theorem CNA_zero (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J) :
    CNA Z (fun _ => 0) u tb = ∅ := by
  have hf := CNA_feasible Z (fun _ => 0) u tb
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hj : p.2 ∈ elig Z := Finset.mem_image.2 ⟨p, hf.1 hp, rfl⟩
  have h0 := hf.2 p.2 hj
  have : 0 < load (CNA Z (fun _ => 0) u tb) p.2 := by
    unfold load; exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
  simp at h0; omega

theorem raise_others (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (hA2 : Assumption2 Z u tb O)
    (j : J) (hj : j ∈ elig Z) (D D' : J → ℕ) (hjj : D j = D' j)
    (hle : ∀ k ∈ elig Z, D k ≤ D' k) (hD : O (CNA Z D u tb) j = true) :
    O (CNA Z D' u tb) j = true := by
  classical
  let Ds : Finset J → J → ℕ := fun s k => if k ∈ s then D' k else D k
  have key : ∀ s : Finset J, s ⊆ (elig Z).erase j → O (CNA Z (Ds s) u tb) j = true := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; have : Ds ∅ = D := by funext k; simp [Ds]
               rw [this]; exact hD
    | insert a s ha ih =>
      intro hs
      have has : a ∈ (elig Z).erase j := hs (Finset.mem_insert_self _ _)
      have ih' := ih ((Finset.subset_insert _ _).trans hs)
      have haP : a ∈ elig Z := Finset.mem_of_mem_erase has
      have haj : j ≠ a := fun h => (Finset.mem_erase.1 has).1 h.symm
      have e1 : Ds (insert a s) = Function.update (Ds s) a (D' a) := by
        funext k; by_cases hk : k = a
        · subst hk; simp [Ds]
        · simp [Ds, hk, Function.update_of_ne hk]
      have e2 : Ds s = Function.update (Ds s) a (D a) := by
        funext k; by_cases hk : k = a
        · subst hk; simp [Ds, ha]
        · simp [Function.update_of_ne hk]
      rw [e1]
      have := (hA2.2 (Ds s) a haP (D a) (D' a) (hle a haP)).2 j hj haj
      rw [e2] at ih'
      exact this ih'
  have hfin := key ((elig Z).erase j) subset_rfl
  rwa [CNA_congr Z (Ds ((elig Z).erase j)) D' u tb (fun k hk => by
    by_cases hkj : k = j
    · subst hkj; simp [Ds, hjj]
    · simp [Ds, Finset.mem_erase, hkj, hk])] at hfin

theorem pred_zero (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (hA2 : Assumption2 Z u tb O)
    (C : J → ℕ) (j : J) (hj : j ∈ elig Z) :
    O (CNA Z (Function.update C j 0) u tb) j = true := by
  refine raise_others Z u tb O hA2 j hj (fun _ => 0) _ (by simp) (fun k _ => Nat.zero_le _) ?_
  rw [CNA_zero]; exact hA2.1 j hj

/-- Specification of one coordinate update. -/
theorem round_spec (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (hA2 : Assumption2 Z u tb O)
    (C : J → ℕ) (j : J) (hj : j ∈ elig Z) :
    capRound Z u tb O C j ≤ C j ∧
    O (CNA Z (Function.update C j (capRound Z u tb O C j)) u tb) j = true ∧
    ∀ c, c ≤ C j → O (CNA Z (Function.update C j c) u tb) j = true →
      c ≤ capRound Z u tb O C j := by
  have hr : capRound Z u tb O C j = (capSearch Z u tb O C j).1 := by
    unfold capRound; rw [if_pos hj]
  rw [hr]; unfold capSearch
  obtain ⟨_, h2, h3, h4⟩ := bs_spec (fun c => O (CNA Z (Function.update C j c) u tb) j)
    (fun a b hab hb => (hA2.2 C j hj a b hab).1 hb) _ 0 (C j) rfl (Nat.zero_le _)
    (pred_zero Z u tb O hA2 C j hj)
  exact ⟨h2, h3, h4⟩

theorem round_le (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (hA2 : Assumption2 Z u tb O) (C : J → ℕ) (j : J) :
    capRound Z u tb O C j ≤ C j := by
  by_cases hj : j ∈ elig Z
  · exact (round_spec Z u tb O hA2 C j hj).1
  · unfold capRound; rw [if_neg hj]

theorem search_count (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (C : J → ℕ) (j : J) (k : ℕ) (hk : C j < 2 ^ k) :
    (capSearch Z u tb O C j).2 ≤ k := by
  unfold capSearch; exact bs_count _ k 0 (C j) (by omega)

end T33Aux
end NudgeCongestion

namespace NudgeCongestion
namespace T33Aux
open Finset

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

theorem cbar_sum (Z : Finset (S × J)) : ∑ j ∈ elig Z, cbar Z j = Z.card := by
  unfold cbar
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
    (fun p hp => Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, hp, rfl⟩))).symm

theorem cbar_le (Z : Finset (S × J)) (j : J) : cbar Z j ≤ Z.card := by
  unfold cbar; exact Finset.card_filter_le _ _

section
variable (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (hA2 : Assumption2 Z u tb O)
include hA2

theorem iter_le_cbar : ∀ t j, capIter Z u tb O (cbar Z) t j ≤ cbar Z j := by
  intro t; induction t with
  | zero => intro j; exact le_rfl
  | succ t ih => intro j; exact (round_le Z u tb O hA2 _ j).trans (ih j)

theorem safe_le_iter (C' : J → ℕ) (hC' : capLE Z C' (cbar Z)) (hs : IsSafeCap Z u tb O C') :
    ∀ t, capLE Z C' (capIter Z u tb O (cbar Z) t) := by
  intro t; induction t with
  | zero => exact hC'
  | succ t ih =>
    intro j hj
    set Ct := capIter Z u tb O (cbar Z) t
    show C' j ≤ capRound Z u tb O Ct j
    refine (round_spec Z u tb O hA2 Ct j hj).2.2 (C' j) (ih j hj) ?_
    refine raise_others Z u tb O hA2 j hj C' _ (by simp) (fun k hk => ?_) (hs j hj)
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [Function.update_of_ne hkj]; exact ih k hk

theorem phi_lt (C : J → ℕ) (hne : capRound Z u tb O C ≠ C) :
    ∑ j ∈ elig Z, capRound Z u tb O C j < ∑ j ∈ elig Z, C j := by
  have hle : ∀ j ∈ elig Z, capRound Z u tb O C j ≤ C j := fun j _ => round_le Z u tb O hA2 C j
  refine lt_of_le_of_ne (Finset.sum_le_sum hle) fun heq => hne ?_
  have := (Finset.sum_eq_sum_iff_of_le hle).1 heq
  funext j
  by_cases hj : j ∈ elig Z
  · exact this j hj
  · unfold capRound; rw [if_neg hj]

theorem exists_stop : ∃ t, 1 ≤ t ∧
    capIter Z u tb O (cbar Z) t = capIter Z u tb O (cbar Z) (t - 1) := by
  by_contra hcon
  push_neg at hcon
  have key : ∀ t, ∑ j ∈ elig Z, capIter Z u tb O (cbar Z) t j + t ≤ Z.card := by
    intro t; induction t with
    | zero => simp [capIter, cbar_sum]
    | succ t ih =>
      have := phi_lt Z u tb O hA2 (capIter Z u tb O (cbar Z) t) (hcon (t + 1) (by omega))
      show ∑ j ∈ elig Z, capRound Z u tb O (capIter Z u tb O (cbar Z) t) j + (t + 1) ≤ Z.card
      omega
  have := key (Z.card + 1); omega

end
end T33Aux
end NudgeCongestion

open NudgeCongestion NudgeCongestion.T33Aux Finset in
theorem solution :
    ∃ K : ℝ, 0 < K ∧
      ∀ (S J : Type) [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
        (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
        (O : Finset (S × J) → J → Bool),
        IsCNAUtility u → Assumption2 Z u tb O →
        ∃ T : ℕ, IsStopRound Z u tb O (cbar Z) T ∧
          (oracleCalls Z u tb O (cbar Z) T : ℝ) ≤
            K * (elig Z).card * (1 + (Z.card : ℝ)) * Real.log (1 + (Z.card : ℝ)) ∧
          IsSafeCap Z u tb O (capIter Z u tb O (cbar Z) T) ∧
          capLE Z (capIter Z u tb O (cbar Z) T) (cbar Z) ∧
          (∀ C : J → ℕ, capLE Z C (cbar Z) → IsSafeCap Z u tb O C →
            capLE Z C (capIter Z u tb O (cbar Z) T)) ∧
          (∀ C' : J → ℕ, IsSafeCap Z u tb O C' → capLE Z C' (cbar Z) →
            (∀ C : J → ℕ, capLE Z C (cbar Z) → IsSafeCap Z u tb O C → capLE Z C C') →
            ∀ j ∈ elig Z, C' j = capIter Z u tb O (cbar Z) T j) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 / Real.log 2, div_pos (by norm_num) hlog2, ?_⟩
  intro S J _ _ _ _ Z u tb O _ hA2
  classical
  set Cit := capIter Z u tb O (cbar Z) with hCit
  have hex := exists_stop Z u tb O hA2
  set T := Nat.find hex with hT
  have hTspec : 1 ≤ T ∧ Cit T = Cit (T - 1) := Nat.find_spec hex
  have hTmin : ∀ t, 1 ≤ t → t < T → Cit t ≠ Cit (t - 1) :=
    fun t ht htT heq => Nat.find_min hex htT ⟨ht, heq⟩
  have hstop : IsStopRound Z u tb O (cbar Z) T := ⟨hTspec.1, hTspec.2, hTmin⟩
  -- fixed point
  have hfix : capRound Z u tb O (Cit T) = Cit T := by
    obtain ⟨s, hs⟩ : ∃ s, T = s + 1 := ⟨T - 1, by omega⟩
    have h2 : Cit T = Cit s := by
      have := hTspec.2; rw [show T - 1 = s by omega] at this; exact this
    have h1 : Cit T = capRound Z u tb O (Cit s) := by
      show capIter Z u tb O (cbar Z) T = _; rw [hs]; rfl
    rw [h2]; rw [← h1, h2]
  have hsafe : IsSafeCap Z u tb O (Cit T) := by
    intro j hj
    have := (round_spec Z u tb O hA2 (Cit T) j hj).2.1
    rw [hfix, Function.update_eq_self] at this
    exact this
  have hle : capLE Z (Cit T) (cbar Z) := fun j _ => iter_le_cbar Z u tb O hA2 T j
  have hgreat : ∀ C : J → ℕ, capLE Z C (cbar Z) → IsSafeCap Z u tb O C → capLE Z C (Cit T) :=
    fun C hC hs => safe_le_iter Z u tb O hA2 C hC hs T
  -- number of rounds
  have hTbound : T ≤ Z.card + 1 := by
    have key : ∀ t, t < T → ∑ j ∈ elig Z, Cit t j + t ≤ Z.card := by
      intro t; induction t with
      | zero => intro _; simp [hCit, capIter, cbar_sum]
      | succ t ih =>
        intro ht
        have hne : Cit (t + 1) ≠ Cit t := hTmin (t + 1) (by omega) ht
        have := phi_lt Z u tb O hA2 (Cit t) hne
        have := ih (by omega)
        show ∑ j ∈ elig Z, capRound Z u tb O (Cit t) j + (t + 1) ≤ Z.card
        omega
    have := key (T - 1) (by omega)
    omega
  -- oracle calls
  set k0 := Nat.log 2 Z.card + 1 with hk0
  have hcalls : oracleCalls Z u tb O (cbar Z) T ≤ T * ((elig Z).card * k0) := by
    unfold oracleCalls
    calc ∑ t ∈ range T, roundCalls Z u tb O (Cit t)
        ≤ ∑ _t ∈ range T, ((elig Z).card * k0) := by
          refine Finset.sum_le_sum fun t _ => ?_
          unfold roundCalls
          calc ∑ j ∈ elig Z, (capSearch Z u tb O (Cit t) j).2 ≤ ∑ _j ∈ elig Z, k0 :=
                Finset.sum_le_sum fun j _ => search_count Z u tb O _ j k0
                  (lt_of_le_of_lt ((iter_le_cbar Z u tb O hA2 t j).trans (cbar_le Z j))
                    (Nat.lt_pow_succ_log_self (by norm_num) _))
            _ = (elig Z).card * k0 := by simp
      _ = T * ((elig Z).card * k0) := by simp
  refine ⟨T, hstop, ?_, hsafe, hle, hgreat, fun C' hs' hle' hdom j hj => ?_⟩
  · have hc : (oracleCalls Z u tb O (cbar Z) T : ℝ) ≤ (T : ℝ) * ((elig Z).card * k0) := by
      exact_mod_cast hcalls
    rcases Nat.eq_zero_or_pos (elig Z).card with hA | hA
    · rw [hA] at hc ⊢; simp at hc ⊢; linarith
    · have hZpos : 1 ≤ Z.card := by
        obtain ⟨j, hj⟩ := Finset.card_pos.1 hA
        obtain ⟨p, hp, _⟩ := Finset.mem_image.1 hj
        exact Finset.card_pos.2 ⟨p, hp⟩
      have hn1 : (1 : ℝ) ≤ Z.card := by exact_mod_cast hZpos
      have hL : (Nat.log 2 Z.card : ℝ) * Real.log 2 ≤ Real.log (1 + Z.card) := by
        rw [← Real.log_pow]
        apply Real.log_le_log (by positivity)
        have := Nat.pow_log_le_self 2 (show Z.card ≠ 0 by omega)
        have : ((2 ^ Nat.log 2 Z.card : ℕ) : ℝ) ≤ Z.card := by exact_mod_cast this
        push_cast at this; linarith
      have hL2 : Real.log 2 ≤ Real.log (1 + Z.card) := Real.log_le_log (by norm_num) (by linarith)
      have hk : (k0 : ℝ) ≤ 2 / Real.log 2 * Real.log (1 + Z.card) := by
        rw [hk0]; push_cast
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; nlinarith
      have hTr : (T : ℝ) ≤ 1 + Z.card := by
        have : (T : ℝ) ≤ (Z.card + 1 : ℕ) := by exact_mod_cast hTbound
        push_cast at this; linarith
      have hA' : (0 : ℝ) ≤ (elig Z).card := Nat.cast_nonneg _
      have hk0nn : (0 : ℝ) ≤ k0 := Nat.cast_nonneg _
      calc (oracleCalls Z u tb O (cbar Z) T : ℝ) ≤ (T : ℝ) * ((elig Z).card * k0) := hc
        _ ≤ (1 + Z.card) * ((elig Z).card * (2 / Real.log 2 * Real.log (1 + Z.card))) := by
          apply mul_le_mul hTr (mul_le_mul_of_nonneg_left hk hA') (by positivity) (by positivity)
        _ = 2 / Real.log 2 * (elig Z).card * (1 + Z.card) * Real.log (1 + Z.card) := by ring
  · exact le_antisymm (hgreat C' hle' hs' j hj) (hdom (Cit T) hle hsafe j hj)
