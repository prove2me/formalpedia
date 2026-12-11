-- Prove2me | solution 1 for PolyVoting.display_2_18
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:55:02.072514+00:00
-- url     : https://prove2.me/submissions/a4b9d613-f857-43bc-92a7-a55e000bd81e

import Definitions.hex_ca.hex_48.Def_PolyVoting_Model

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace PolyVoting

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K : ℕ} {α : ℝ} {n₀ : Fin K → ℕ}

private def idle (M : Model μ K α n₀) (t : ℕ) : Set Ω :=
  {ω | M.n (t + 1) ω = M.n t ω}

private noncomputable def reward (M : Model μ K α n₀) (t : ℕ) (j : Fin K) : Set Ω :=
  {ω | M.n (t + 1) ω = M.n t ω + Pi.single j 1}

private noncomputable def indicatorOne (s : Set Ω) : Ω → ℝ :=
  s.indicator (fun _ => 1)

private theorem measurable_idle (M : Model μ K α n₀) (t : ℕ) :
    MeasurableSet (idle M t) :=
  measurableSet_eq_fun ((M.adapted (t + 1)).mono (M.ℱ.le _) le_rfl)
    ((M.adapted t).mono (M.ℱ.le _) le_rfl)

private theorem measurable_reward (M : Model μ K α n₀) (t : ℕ) (j : Fin K) :
    MeasurableSet (reward M t j) :=
  measurableSet_eq_fun ((M.adapted (t + 1)).mono (M.ℱ.le _) le_rfl)
    (((M.adapted t).mono (M.ℱ.le _) le_rfl).add measurable_const)

private theorem not_reward_of_idle (M : Model μ K α n₀) (t : ℕ) (ω : Ω)
    (h : ω ∈ idle M t) (j : Fin K) : ω ∉ reward M t j := by
  intro hj
  have he := congrFun (h.symm.trans hj) j
  simp at he

private theorem not_reward_of_reward (M : Model μ K α n₀) (t : ℕ) (ω : Ω)
    {i j : Fin K} (h : ω ∈ reward M t i) (hne : i ≠ j) : ω ∉ reward M t j := by
  intro hj
  have he := congrFun (h.symm.trans hj) i
  simp [Pi.single_eq_of_ne hne] at he

private theorem total_of_reward (M : Model μ K α n₀) (t : ℕ) (ω : Ω)
    (j : Fin K) (h : ω ∈ reward M t j) : M.total (t + 1) ω = M.total t ω + 1 := by
  change M.n (t + 1) ω = M.n t ω + Pi.single j 1 at h
  simp [Model.total, h, Finset.sum_add_distrib]

private theorem ae_idle_or_reward (M : Model μ K α n₀) (t : ℕ)
    (hpos : ∀ᵐ ω ∂μ, 0 < M.total t ω) :
    ∀ᵐ ω ∂μ, ω ∈ idle M t ∨ ∃ j, ω ∈ reward M t j := by
  classical
  let I := indicatorOne (idle M t)
  let J := fun j => indicatorOne (reward M t j)
  let S : Ω → ℝ := I + ∑ j, J j
  let one : Ω → ℝ := fun _ => 1
  have hi : Integrable I μ := (integrable_const (1 : ℝ)).indicator (measurable_idle M t)
  have hj (j : Fin K) : Integrable (J j) μ :=
    (integrable_const (1 : ℝ)).indicator (measurable_reward M t j)
  have hs : Integrable S μ := hi.add (integrable_finsetSum' _ fun j _ => hj j)
  have hcond : μ[S | M.ℱ t] =ᵐ[μ] one := by
    refine (condExp_add hi (integrable_finsetSum' _ fun j _ => hj j) _).trans ?_
    refine ((M.step_idle t).add ((condExp_finsetSum (fun j _ => hj j) _).trans
      (eventuallyEq_sum fun j _ => M.step_reward t j))).trans ?_
    filter_upwards [hpos] with ω hω
    have hp : (0 : ℝ) < (M.total t ω : ℝ) := by exact_mod_cast hω
    simp only [Pi.add_apply, Finset.sum_apply, one]
    change 1 - (M.total t ω : ℝ) ^ (-α) +
      (∑ j, (M.n t ω j : ℝ) / (M.total t ω : ℝ) ^ (1 + α)) = 1
    have htotal : (∑ j, (M.n t ω j : ℝ)) = (M.total t ω : ℝ) := by
      simp [Model.total]
    rw [← Finset.sum_div, htotal, Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_one]
    field_simp [ne_of_gt hp, ne_of_gt (Real.rpow_pos_of_pos hp α)]
    ring
  have hone (ω : Ω) (he : ω ∈ idle M t ∨ ∃ j, ω ∈ reward M t j) : S ω = 1 := by
    rcases he with he | ⟨j, he⟩
    · simp [S, I, J, indicatorOne, he, not_reward_of_idle M t ω he, Finset.sum_apply]
    · have hi' : ω ∉ idle M t := fun h => not_reward_of_idle M t ω h j he
      have hsum : (∑ i, J i ω) = J j ω := by
        apply Finset.sum_eq_single j
        · intro i _ hij
          simp [J, indicatorOne, not_reward_of_reward M t ω he (Ne.symm hij)]
        · simp
      simpa [S, I, J, indicatorOne, hi', he, Finset.sum_apply] using hsum
  have hzero (ω : Ω) (hi' : ω ∉ idle M t) (hj' : ∀ j, ω ∉ reward M t j) : S ω = 0 := by
    simp [S, I, J, indicatorOne, hi', hj', Finset.sum_apply]
  have hle : S ≤ᵐ[μ] one := by
    apply Filter.Eventually.of_forall
    intro ω
    by_cases he : ω ∈ idle M t ∨ ∃ j, ω ∈ reward M t j
    · rw [hone ω he]
    · rw [hzero ω (fun h => he (Or.inl h)) (fun j h => he (Or.inr ⟨j, h⟩))]
      exact zero_le_one
  have heq : S =ᵐ[μ] one := (integral_eq_iff_of_ae_le hs (integrable_const 1) hle).mp <|
    (integral_condExp (M.ℱ.le t)).symm.trans (integral_congr_ae hcond)
  filter_upwards [heq] with ω hω
  by_contra he
  rw [hzero ω (fun h => he (Or.inl h)) (fun j h => he (Or.inr ⟨j, h⟩))] at hω
  exact zero_ne_one hω

private theorem ae_total_pos (M : Model μ K α n₀) (t : ℕ) : ∀ᵐ ω ∂μ, 0 < M.total t ω := by
  induction t with
  | zero =>
      exact Filter.Eventually.of_forall fun ω => by
        simpa [Model.total, M.init ω] using (Nat.succ_le_iff.mp M.one_le_total)
  | succ t ih =>
      filter_upwards [ih, ae_idle_or_reward M t ih] with ω hp hstep
      rcases hstep with h | ⟨j, h⟩
      · simpa only [Model.total, show M.n (t + 1) ω = M.n t ω from h] using hp
      · rw [total_of_reward M t ω j h]
        exact Nat.zero_lt_succ _

private theorem conditional_indicator_mul {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {s : Set Ω} {f : Ω → ℝ}
    (hs : @MeasurableSet Ω mΩ s) (hf : StronglyMeasurable[m] f) (hb : ∀ ω, ‖f ω‖ ≤ 1) :
    Integrable (s.indicator f) μ ∧ μ[s.indicator f | m] =ᵐ[μ] f * μ[indicatorOne s | m] := by
  have hI : Integrable (indicatorOne s) μ := (integrable_const (1 : ℝ)).indicator hs
  have hprod : Integrable (f * indicatorOne s) μ :=
    hI.bdd_mul (hf.mono hm).aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have heq : s.indicator f = f * indicatorOne s := by
    ext ω
    by_cases h : ω ∈ s <;> simp [indicatorOne, h]
  rw [heq]
  exact ⟨hprod, condExp_mul_of_stronglyMeasurable_left hf hprod hI⟩

end PolyVoting

open PolyVoting

theorem solution {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} {α : ℝ} {n₀ : Fin K → ℕ} (M : Model μ K α n₀)
    (k : Fin K) (t : ℕ) :
    μ[M.share k (t + 1) | M.ℱ t] =ᵐ[μ] fun ω =>
      (M.n t ω k : ℝ) / (M.total t ω : ℝ) * (1 - 1 / (M.total t ω : ℝ) ^ α) +
        (M.n t ω k : ℝ) / ((M.total t ω : ℝ) + 1) *
          (((M.total t ω : ℝ) - (M.n t ω k : ℝ)) / (M.total t ω : ℝ) ^ (1 + α)) +
        ((M.n t ω k : ℝ) + 1) / ((M.total t ω : ℝ) + 1) *
          ((M.n t ω k : ℝ) / (M.total t ω : ℝ) ^ (1 + α)) := by
  classical
  let F : Ω → ℝ := M.share k t
  let G (j : Fin K) (ω : Ω) : ℝ :=
    ((M.n t ω k : ℝ) + (((Pi.single j 1 : Fin K → ℕ) k : ℕ) : ℝ)) / ((M.total t ω : ℝ) + 1)
  have hn (j : Fin K) : Measurable[M.ℱ t] (fun ω => (M.n t ω j : ℝ)) :=
    (Measurable.of_discrete (f := fun x : ℕ => (x : ℝ))).comp ((measurable_pi_apply j).comp (M.adapted t))
  have hN : Measurable[M.ℱ t] (fun ω => (M.total t ω : ℝ)) := by
    simp only [Model.total, Nat.cast_sum]
    exact Finset.measurable_sum _ fun j _ => hn j
  have hle (ω : Ω) : (M.n t ω k : ℝ) ≤ (M.total t ω : ℝ) := by
    exact_mod_cast (Finset.single_le_sum (f := fun j => M.n t ω j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ k))
  have hF : StronglyMeasurable[M.ℱ t] F := ((hn k).div hN).stronglyMeasurable
  have bF (ω : Ω) : ‖F ω‖ ≤ 1 := by
    change ‖(M.n t ω k : ℝ) / (M.total t ω : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (hle ω) (by positivity)
  have hG (j : Fin K) : StronglyMeasurable[M.ℱ t] (G j) :=
    (((hn k).add measurable_const).div (hN.add measurable_const)).stronglyMeasurable
  have bG (j : Fin K) (ω : Ω) : ‖G j ω‖ ≤ 1 := by
    dsimp [G]
    rw [abs_of_nonneg (by positivity)]
    have hsingle : (((Pi.single j 1 : Fin K → ℕ) k : ℕ) : ℝ) ≤ 1 := by
      by_cases h : k = j
      · subst k; simp
      · simp [Pi.single_eq_of_ne h]
    exact div_le_one_of_le₀ (add_le_add (hle ω) hsingle) (by positivity)
  obtain ⟨hi, hci⟩ := conditional_indicator_mul (M.ℱ.le t) (measurable_idle M t) hF bF (μ := μ)
  have hrew (j : Fin K) :=
    conditional_indicator_mul (M.ℱ.le t) (measurable_reward M t j) (hG j) (bG j) (μ := μ)
  have hsplit : M.share k (t + 1) =ᵐ[μ]
      (idle M t).indicator F + ∑ j, (reward M t j).indicator (G j) := by
    filter_upwards [ae_idle_or_reward M t (ae_total_pos M t)] with ω hstep
    rcases hstep with h | ⟨j, h⟩
    · have he : M.n (t + 1) ω = M.n t ω := h
      simp [F, Model.share, Model.total, he, h, not_reward_of_idle M t ω h, Finset.sum_apply]
    · have hnot : ω ∉ idle M t := fun hi' => not_reward_of_idle M t ω hi' j h
      have hsum : (∑ i, (reward M t i).indicator (G i) ω) = G j ω := by
        rw [Finset.sum_eq_single j]
        · simp [h]
        · intro i _ hij
          simp [not_reward_of_reward M t ω h (Ne.symm hij)]
        · simp
      have he : M.n (t + 1) ω = M.n t ω + Pi.single j 1 := h
      simp [Model.share, he, total_of_reward M t ω j h, hnot, Finset.sum_apply, hsum, G]
  refine (condExp_congr_ae hsplit).trans <|
    (condExp_add hi (integrable_finsetSum' _ fun j _ => (hrew j).1) _).trans ?_
  refine ((hci.trans ((Filter.EventuallyEq.rfl : F =ᵐ[μ] F).mul (M.step_idle t))).add
    ((condExp_finsetSum (fun j _ => (hrew j).1) _).trans (eventuallyEq_sum fun j _ =>
      (hrew j).2.trans ((Filter.EventuallyEq.rfl : G j =ᵐ[μ] G j).mul (M.step_reward t j))))).trans ?_
  filter_upwards [ae_total_pos M t] with ω hω
  have hp : (0 : ℝ) < (M.total t ω : ℝ) := by exact_mod_cast hω
  simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply]
  let N : ℝ := (M.total t ω : ℝ)
  let a (j : Fin K) : ℝ := M.n t ω j
  change F ω * (1 - N ^ (-α)) + (∑ j, G j ω * (a j / N ^ (1 + α))) = _
  have hsum : (∑ j ∈ Finset.univ.erase k, a j) = N - a k := by
    apply eq_sub_of_add_eq
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    simp [N, a, Model.total]
  have hother : (∑ j ∈ Finset.univ.erase k, G j ω * (a j / N ^ (1 + α))) =
      a k / (N + 1) * ((N - a k) / N ^ (1 + α)) := by
    rw [← hsum, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : k ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    simp [G, a, N, Pi.single_eq_of_ne hjk]
  have hreward := (Finset.sum_erase_add Finset.univ
    (fun j => G j ω * (a j / N ^ (1 + α))) (Finset.mem_univ k)).symm
  rw [hreward, hother, Real.rpow_neg (show 0 ≤ N from hp.le), ← add_assoc]
  simp [F, G, a, N, Model.share, one_div]
