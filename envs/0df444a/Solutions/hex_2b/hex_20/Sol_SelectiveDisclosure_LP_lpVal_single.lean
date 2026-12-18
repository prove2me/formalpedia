-- Prove2me | solution 1 for SelectiveDisclosure.LP.lpVal_single
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:03:22.300902+00:00
-- url     : https://prove2.me/submissions/e9464d35-1cd9-44a4-a844-14be6038ada4

import Mathlib
import Definitions.hex_19.hex_f3.Def_SelectiveDisclosure_recLP

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace LP

namespace LPSingle

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable (E : Environment Θ A)

theorem astar_nonempty [Nonempty A] (π : Θ → ℝ) : (E.Astar π).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (E.recvPayoff π) Finset.univ_nonempty
  exact ⟨a, fun a' => ha a' (Finset.mem_univ _)⟩

theorem us_le_uBar {π : Θ → ℝ} {a : A} (ha : a ∈ E.Astar π) : E.us a ≤ E.uBar π :=
  le_csSup ((Set.toFinite _).image _ |>.bddAbove) ⟨a, ha, rfl⟩

theorem uBar_mem [Nonempty A] (π : Θ → ℝ) : ∃ a ∈ E.Astar π, E.us a = E.uBar π := by
  have hne : (E.us '' E.Astar π).Nonempty := (astar_nonempty E π).image _
  obtain ⟨a, ha, h⟩ := hne.csSup_mem ((Set.toFinite _).image E.us)
  exact ⟨a, ha, h⟩

theorem continuous_lpObj (v : ℝ) : Continuous (lpObj E v) := by
  unfold lpObj; fun_prop

theorem isClosed_jointSet (b : Θ → ℝ) : IsClosed (jointSet E b) := by
  have h1 : IsClosed {J : Θ → Option A → ℝ | ∀ θ o, 0 ≤ J θ o} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun θ => isClosed_iInter fun o =>
      isClosed_le continuous_const ((continuous_apply o).comp (continuous_apply θ))
  have h2 : IsClosed {J : Θ → Option A → ℝ | ∀ θ, ∑ o, J θ o = b θ} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun θ => isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {J : Θ → Option A → ℝ | Obedient E J} := by
    simp only [Obedient, Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun a' => isClosed_le continuous_const
      (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem jointSet_bound {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b) (θ : Θ)
    (o : Option A) : J θ o ≤ b θ := by
  rw [← hJ.2.1 θ]
  exact Finset.single_le_sum (fun o _ => hJ.1 θ o) (Finset.mem_univ o)

theorem isCompact_jointSet (b : Θ → ℝ) : IsCompact (jointSet E b) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_jointSet E b) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ θ, |b θ|, fun J hJ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _)).2 fun θ => ?_
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _)).2 fun o => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hJ.1 θ o)]
  exact (jointSet_bound E hJ θ o).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun θ => |b θ|) (fun θ _ => abs_nonneg _) (Finset.mem_univ θ)))

/-- the all-conceal joint -/
def concealJ (b : Θ → ℝ) : Θ → Option A → ℝ := fun θ o => if o = none then b θ else 0

theorem concealJ_mem {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) : concealJ b ∈ jointSet E b := by
  refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
  · unfold concealJ; split_ifs; exact hb θ; exact le_refl _
  · simp [concealJ]
  · simp [concealJ]

theorem bddAbove_lpObj (v : ℝ) (b : Θ → ℝ) : BddAbove (lpObj E v '' jointSet E b) :=
  ((isCompact_jointSet E b).image (continuous_lpObj E v)).isBounded.bddAbove

theorem le_lpVal {v : ℝ} {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b) :
    lpObj E v J ≤ lpVal E v b :=
  le_csSup (bddAbove_lpObj E v b) ⟨J, hJ, rfl⟩

/-- a sender-preferred best reply at the point mass -/
theorem exists_state_act [Nonempty A] (θ : Θ) :
    ∃ a ∈ E.Astar (Pi.single θ 1), E.us a = E.uState θ := uBar_mem E _

theorem recvPayoff_single (θ : Θ) (a : A) : E.recvPayoff (Pi.single θ 1) a = E.ur θ a := by
  unfold Environment.recvPayoff
  rw [Finset.sum_eq_single θ]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

/-- revealing the state and disclosing iff it beats `v` -/
theorem sum_max_le_lpVal [Nonempty A] (v : ℝ) {q : Θ → ℝ} (hq : q ∈ stdSimplex ℝ Θ) :
    ∑ θ, q θ * max (E.uState θ) v ≤ lpVal E v q := by
  classical
  choose ac hac hus using exists_state_act E
  let J : Θ → Option A → ℝ := fun θ o =>
    if v ≤ E.uState θ then (if o = some (ac θ) then q θ else 0) else (if o = none then q θ else 0)
  have hJ : J ∈ jointSet E q := by
    refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
    · simp only [J]; split_ifs <;> first | exact hq.1 θ | exact le_refl _
    · simp only [J]; split_ifs <;> simp
    · refine Finset.sum_nonneg fun θ _ => ?_
      by_cases h1 : v ≤ E.uState θ
      · by_cases h2 : a = ac θ
        · have hJa : J θ (some a) = q θ := by simp [J, h1, h2]
          have := hac θ a'
          rw [recvPayoff_single, recvPayoff_single] at this
          rw [hJa, h2]
          exact mul_nonneg (hq.1 θ) (by linarith)
        · have hJa : J θ (some a) = 0 := by simp [J, h1, h2]
          rw [hJa, zero_mul]
      · have hJa : J θ (some a) = 0 := by simp [J, h1]
        rw [hJa, zero_mul]
  have hobj : lpObj E v J = ∑ θ, q θ * max (E.uState θ) v := by
    unfold lpObj
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [J]
    split_ifs with h1
    · rw [Finset.sum_eq_single (some (ac θ))]
      · simp [val, hus θ, max_eq_left h1]
      · intro o _ ho; simp [ho]
      · simp
    · rw [Finset.sum_eq_single none]
      · simp [val, max_eq_right (le_of_lt (not_le.1 h1))]
      · intro o _ ho; simp [ho]
      · simp
  rw [← hobj]
  exact le_lpVal E hJ

/-- at a point mass the program is worth `max(u(θ), v)` -/
theorem lpVal_single_le [Nonempty A] (v : ℝ) (θ : Θ) :
    lpVal E v (Pi.single θ 1) ≤ max (E.uState θ) v := by
  refine csSup_le ⟨_, _, concealJ_mem E (fun θ' => by
    by_cases h : θ' = θ <;> simp [Pi.single_apply, h]), rfl⟩ ?_
  rintro _ ⟨J, hJ, rfl⟩
  have hrow : ∀ θ', θ' ≠ θ → ∀ o, J θ' o = 0 := by
    intro θ' h o
    have := jointSet_bound E hJ θ' o
    simp only [Pi.single_apply, h, if_false] at this
    exact le_antisymm this (hJ.1 θ' o)
  unfold lpObj
  rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [hrow θ' h]) (by simp)]
  have hsum : ∑ o, J θ o = 1 := by rw [hJ.2.1 θ]; simp
  calc ∑ o, J θ o * val E v o ≤ ∑ o, J θ o * max (E.uState θ) v := by
        refine Finset.sum_le_sum fun o _ => ?_
        cases o with
        | none => exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hJ.1 θ none)
        | some a =>
          by_cases hz : J θ (some a) = 0
          · rw [hz, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (hJ.1 θ (some a))
            have hpos : 0 < J θ (some a) := lt_of_le_of_ne (hJ.1 θ (some a)) (Ne.symm hz)
            have hA : a ∈ E.Astar (Pi.single θ 1) := by
              intro a'
              have hob := hJ.2.2 a a'
              rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [hrow θ' h]) (by simp)] at hob
              rw [recvPayoff_single, recvPayoff_single]
              have := (mul_nonneg_iff_of_pos_left hpos).1 hob
              linarith
            exact (us_le_uBar E hA).trans (le_max_left _ _)
    _ = max (E.uState θ) v := by rw [← Finset.sum_mul, hsum, one_mul]


end LPSingle

end LP

end SelectiveDisclosure

open SelectiveDisclosure in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (v : ℝ) (θ : Θ) :
    LP.lpVal E v (Pi.single θ 1) = max (E.uState θ) v := by
  refine le_antisymm (LP.LPSingle.lpVal_single_le E v θ) ?_
  have hq : (Pi.single θ 1 : Θ → ℝ) ∈ stdSimplex ℝ Θ := by
    refine ⟨fun θ' => ?_, ?_⟩
    · by_cases h : θ' = θ <;> simp [Pi.single_apply, h]
    · simp
  have := LP.LPSingle.sum_max_le_lpVal E v hq
  rwa [Finset.sum_eq_single θ (fun θ' _ h => by simp [h]) (by simp), Pi.single_eq_same,
    one_mul] at this
