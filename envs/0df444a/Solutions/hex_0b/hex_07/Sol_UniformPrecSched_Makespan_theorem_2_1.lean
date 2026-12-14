-- Prove2me | solution 1 for UniformPrecSched.Makespan.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T22:59:16.756544+00:00
-- url     : https://prove2.me/submissions/8f51f060-7644-453c-94f1-933004aab09b

import Mathlib
import Definitions.hex_90.hex_0e.Def_UniformPrecSched_Makespan_Model
set_option autoImplicit false
open MeasureTheory

namespace UniformPrecSched.Makespan
variable {n m : ℕ}

lemma classSpeed_injective (I : Instance n m) : Function.Injective (classSpeed I) := by
  intro a b h
  unfold classSpeed at h
  exact Fin.rev_injective (((speedSet I).orderEmbOfFin rfl).injective h)

lemma classSpeed_mem (I : Instance n m) (κ : Fin (numSpeeds I)) :
    ∃ i, I.s i = classSpeed I κ := by
  have h : classSpeed I κ ∈ speedSet I := Finset.orderEmbOfFin_mem _ _ _
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
  exact ⟨i, hi⟩

lemma classSpeed_pos (I : Instance n m) (κ : Fin (numSpeeds I)) : 0 < classSpeed I κ := by
  obtain ⟨i, hi⟩ := classSpeed_mem I κ
  rw [← hi]; exact I.s_pos i

lemma classCount_pos (I : Instance n m) (κ : Fin (numSpeeds I)) : 0 < classCount I κ := by
  obtain ⟨i, hi⟩ := classSpeed_mem I κ
  unfold classCount
  exact Finset.card_pos.2 ⟨i, by simp [hi]⟩

lemma classLoad_nonneg (I : Instance n m) (k : Assignment I) (κ : Fin (numSpeeds I)) :
    0 ≤ classLoad I k κ := by
  unfold classLoad
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
  exact div_nonneg (I.p_pos j).le (classSpeed_pos I κ).le

lemma dur {I : Instance n m} {k : Assignment I} {σ : Schedule I}
    (hσ : IsSpeedListSchedule I k σ) (j : Fin n) :
    σ.C j - σ.S j = I.p j / classSpeed I (k j) := by
  unfold Schedule.C
  rw [← hσ.1 j]; ring

noncomputable def cnt (I : Instance n m) (k : Assignment I) (σ : Schedule I)
    (κ : Fin (numSpeeds I)) (t : ℝ) : ENNReal :=
  ∑ j ∈ Finset.univ.filter (fun j => k j = κ), (Set.Ico (σ.S j) (σ.C j)).indicator (1 : ℝ → ENNReal) t

def E (I : Instance n m) (k : Assignment I) (σ : Schedule I) (κ : Fin (numSpeeds I)) : Set ℝ :=
  {t | ((classCount I κ : ℕ) : ENNReal) ≤ cnt I k σ κ t}

lemma cnt_meas (I : Instance n m) (k : Assignment I) (σ : Schedule I) (κ : Fin (numSpeeds I)) :
    Measurable (cnt I k σ κ) := by
  unfold cnt
  exact Finset.measurable_sum _ (fun j _ => measurable_one.indicator measurableSet_Ico)

lemma E_vol {I : Instance n m} {k : Assignment I} {σ : Schedule I}
    (hσ : IsSpeedListSchedule I k σ) (κ : Fin (numSpeeds I)) :
    volume (E I k σ κ) ≤ ENNReal.ofReal (classLoad I k κ) := by
  have hm := classCount_pos I κ
  have h1 : ((classCount I κ : ℕ) : ENNReal) * volume (E I k σ κ) ≤ ∫⁻ t, cnt I k σ κ t :=
    mul_meas_ge_le_lintegral₀ (cnt_meas I k σ κ).aemeasurable _
  have h2 : ∫⁻ t, cnt I k σ κ t
      = ∑ j ∈ Finset.univ.filter (fun j => k j = κ), ENNReal.ofReal (I.p j / classSpeed I κ) := by
    unfold cnt
    rw [lintegral_finset_sum _ (fun j _ => measurable_one.indicator measurableSet_Ico)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, dur hσ j]
    have : k j = κ := (Finset.mem_filter.1 hj).2
    rw [this]
  have h3 : ∑ j ∈ Finset.univ.filter (fun j => k j = κ), ENNReal.ofReal (I.p j / classSpeed I κ)
      = ((classCount I κ : ℕ) : ENNReal) * ENNReal.ofReal (classLoad I k κ) := by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun j _ => div_nonneg (I.p_pos j).le (classSpeed_pos I κ).le)]
    rw [show ((classCount I κ : ℕ) : ENNReal) = ENNReal.ofReal (classCount I κ : ℝ) from
      (ENNReal.ofReal_natCast _).symm, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold classLoad
    have : (classCount I κ : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  rw [h2, h3] at h1
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hm.ne') (by simp)).1 h1

lemma busy_mem {I : Instance n m} {k : Assignment I} {σ : Schedule I}
    (hσ : IsSpeedListSchedule I k σ) (κ : Fin (numSpeeds I)) (t : ℝ)
    (h : ∀ i, I.s i = classSpeed I κ → ∃ j', σ.μ j' = i ∧ σ.S j' ≤ t ∧ t < σ.C j') :
    t ∈ E I k σ κ := by
  classical
  unfold E
  simp only [Set.mem_setOf_eq]
  have hc : cnt I k σ κ t = (((Finset.univ.filter (fun j => k j = κ)).filter
      (fun j => t ∈ Set.Ico (σ.S j) (σ.C j))).card : ENNReal) := by
    unfold cnt
    simp only [Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
  rw [hc]
  refine Nat.cast_le.2 ?_
  unfold classCount
  refine Finset.card_le_card_of_surjOn σ.μ ?_
  intro i hi
  have hi' : I.s i = classSpeed I κ := by simpa using hi
  obtain ⟨j', hj1, hj2, hj3⟩ := h i hi'
  refine ⟨j', ?_, hj1⟩
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
  refine ⟨?_, hj2, hj3⟩
  have hk : k j' = κ := by
    apply classSpeed_injective I
    rw [← hσ.1 j', hj1, hi']
  simpa using hk

lemma cover {I : Instance n m} {k : Assignment I} {σ : Schedule I}
    (hσ : IsSpeedListSchedule I k σ) (j : Fin n) :
    ∃ c : Finset (Fin n), j ∈ c ∧ IsJobChain I c ∧ (∀ i ∈ c, i = j ∨ I.prec i j) ∧
      Set.Ico 0 (σ.C j) ⊆ (⋃ i ∈ c, Set.Ico (σ.S i) (σ.C i)) ∪ ⋃ κ, E I k σ κ := by
  classical
  haveI : IsTrans (Fin n) I.prec := ⟨I.prec_trans⟩
  haveI : IsIrrefl (Fin n) I.prec := ⟨I.prec_irrefl⟩
  have wf : WellFounded I.prec := Finite.wellFounded_of_trans_of_irrefl _
  induction j using wf.induction with
  | _ j ih =>
  by_cases hex : ∃ j', I.prec j' j
  · have hne : (Finset.univ.filter (fun j' => I.prec j' j)).Nonempty := by
      obtain ⟨j', hj'⟩ := hex
      exact ⟨j', by simpa using hj'⟩
    obtain ⟨j', hj'mem, hmax⟩ := Finset.exists_max_image _ σ.C hne
    have hj' : I.prec j' j := by simpa using hj'mem
    obtain ⟨c', hjc', hch', hle', hcov'⟩ := ih j' hj'
    have hjn : j ∉ c' := by
      intro hj
      rcases hle' j hj with h | h
      · exact I.prec_irrefl _ (h ▸ hj')
      · exact I.prec_irrefl _ (I.prec_trans _ _ _ h hj')
    refine ⟨insert j c', Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
    · unfold IsJobChain
      rw [Finset.coe_insert]
      refine hch'.insert fun b hb _ => Or.inr ?_
      rcases hle' b hb with h | h
      · exact h ▸ hj'
      · exact I.prec_trans _ _ _ h hj'
    · intro i hi
      rcases Finset.mem_insert.1 hi with h | h
      · exact Or.inl h
      · rcases hle' i h with h' | h'
        · exact Or.inr (h' ▸ hj')
        · exact Or.inr (I.prec_trans _ _ _ h' hj')
    · intro t ht
      obtain ⟨ht0, htC⟩ := ht
      by_cases h1 : t < σ.C j'
      · rcases hcov' ⟨ht0, h1⟩ with h | h
        · left
          obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.1 h
          exact Set.mem_iUnion₂.2 ⟨i, Finset.mem_insert_of_mem hi, hti⟩
        · exact Or.inr h
      · push_neg at h1
        by_cases h2 : σ.S j ≤ t
        · left
          exact Set.mem_iUnion₂.2 ⟨j, Finset.mem_insert_self _ _, h2, htC⟩
        · push_neg at h2
          right
          refine Set.mem_iUnion.2 ⟨k j, busy_mem hσ _ t fun i hi => ?_⟩
          refine hσ.2 t i j ht0 hi (fun j'' hj'' => ?_) h2
          exact (hmax j'' (by simpa using hj'')).trans h1
  · push_neg at hex
    refine ⟨{j}, Finset.mem_singleton_self _, ?_, ?_, ?_⟩
    · unfold IsJobChain; simp
    · intro i hi; exact Or.inl (Finset.mem_singleton.1 hi)
    · intro t ht
      obtain ⟨ht0, htC⟩ := ht
      by_cases h2 : σ.S j ≤ t
      · left
        exact Set.mem_iUnion₂.2 ⟨j, Finset.mem_singleton_self _, h2, htC⟩
      · push_neg at h2
        right
        refine Set.mem_iUnion.2 ⟨k j, busy_mem hσ _ t fun i hi => ?_⟩
        exact hσ.2 t i j ht0 hi (fun j'' hj'' => absurd hj'' (hex j'')) h2

lemma bound {I : Instance n m} {k : Assignment I} {σ : Schedule I}
    (hσ : IsSpeedListSchedule I k σ) (j : Fin n) :
    σ.C j ≤ chainBound I k + ∑ κ, classLoad I k κ := by
  classical
  obtain ⟨c, -, hch, -, hcov⟩ := cover hσ j
  have hcmem : c ∈ chains I := by
    unfold chains; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hch⟩
  have hcb : chainLength I k c ≤ chainBound I k := Finset.le_sup' (chainLength I k) hcmem
  have hCnn : 0 ≤ σ.C j := by
    have := dur hσ j
    have := σ.S_nonneg j
    have : 0 ≤ I.p j / classSpeed I (k j) := div_nonneg (I.p_pos j).le (classSpeed_pos I _).le
    linarith
  have hcl : 0 ≤ ∑ i ∈ c, I.p i / classSpeed I (k i) := Finset.sum_nonneg fun i _ =>
    div_nonneg (I.p_pos i).le (classSpeed_pos I _).le
  have hsum : 0 ≤ ∑ κ, classLoad I k κ := Finset.sum_nonneg fun κ _ => classLoad_nonneg I k κ
  have h1 : volume (Set.Ico (0:ℝ) (σ.C j)) ≤
      ∑ i ∈ c, ENNReal.ofReal (I.p i / classSpeed I (k i)) +
      ∑ κ, ENNReal.ofReal (classLoad I k κ) := by
    calc volume (Set.Ico (0:ℝ) (σ.C j))
        ≤ volume ((⋃ i ∈ c, Set.Ico (σ.S i) (σ.C i)) ∪ ⋃ κ, E I k σ κ) := measure_mono hcov
      _ ≤ volume (⋃ i ∈ c, Set.Ico (σ.S i) (σ.C i)) + volume (⋃ κ, E I k σ κ) :=
          measure_union_le _ _
      _ ≤ _ := by
        refine add_le_add ?_ ?_
        · refine (measure_biUnion_finset_le c _).trans ?_
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.volume_Ico, dur hσ i]
        · refine (measure_iUnion_fintype_le _ _).trans ?_
          exact Finset.sum_le_sum fun κ _ => E_vol hσ κ
  rw [Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (I.p_pos i).le (classSpeed_pos I _).le),
    ← ENNReal.ofReal_sum_of_nonneg (fun κ _ => classLoad_nonneg I k κ),
    ← ENNReal.ofReal_add hcl hsum] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h1
  have : chainLength I k c = ∑ i ∈ c, I.p i / classSpeed I (k i) := rfl
  linarith

theorem main {n m : ℕ} (I : Instance n m) (k : Assignment I) (σ : Schedule I)
    (hσ : IsSpeedListSchedule I k σ) :
    σ.makespan ≤ chainBound I k + ∑ κ, classLoad I k κ := by
  classical
  unfold Schedule.makespan
  split_ifs with h
  · obtain ⟨jl, -, hjl⟩ := Finset.exists_mem_eq_sup' h σ.C
    rw [hjl]
    exact bound hσ jl
  · have h0 : chainLength I k ∅ ≤ chainBound I k :=
      Finset.le_sup' (chainLength I k) (by
        unfold chains; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp [IsJobChain, IsChain]⟩)
    have : chainLength I k ∅ = 0 := by simp [chainLength]
    have hsum : 0 ≤ ∑ κ, classLoad I k κ := Finset.sum_nonneg fun κ _ => classLoad_nonneg I k κ
    linarith

end UniformPrecSched.Makespan

theorem solution {n m : ℕ} (I : UniformPrecSched.Makespan.Instance n m)
    (k : UniformPrecSched.Makespan.Assignment I) (σ : UniformPrecSched.Makespan.Schedule I)
    (hσ : UniformPrecSched.Makespan.IsSpeedListSchedule I k σ) :
    σ.makespan ≤ UniformPrecSched.Makespan.chainBound I k +
      ∑ κ, UniformPrecSched.Makespan.classLoad I k κ :=
  UniformPrecSched.Makespan.main I k σ hσ
