-- Prove2me | solution 1 for RiskBasedADL.characterization_path_independence_leverage_priority
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:22:36.413529+00:00
-- url     : https://prove2.me/submissions/0d23fbeb-8e73-4026-ad06-c1abe454b402

import Mathlib
import Definitions.hex_55.hex_7c.Def_RiskBasedADL_Mechanism
import Theorems.hex_aa.hex_6f.Thm_RiskBasedADL_claim1_below_threshold_untouched
import Theorems.hex_28.hex_20.Thm_RiskBasedADL_claim2_above_threshold_equalized

open Filter Topology

namespace RBADL_MECH3
open RiskBasedADL

variable {n : ℕ}

/-! ### Scalar facts -/

lemma term_split (q a t t1 : ℝ) (ha : 0 ≤ a) (htt : t ≤ t1) :
    max (q - max (q - a * t1) 0 - a * t) 0 = max (q - a * t) 0 - max (q - a * t1) 0 := by
  have : a * t ≤ a * t1 := mul_le_mul_of_nonneg_left htt ha
  simp only [max_def]; split_ifs <;> linarith

lemma term_zero (q a t t1 : ℝ) (ha : 0 ≤ a) (htt : t1 ≤ t) :
    max (q - max (q - a * t1) 0 - a * t) 0 = 0 := by
  have : a * t1 ≤ a * t := mul_le_mul_of_nonneg_left htt ha
  simp only [max_def]; split_ifs <;> linarith

lemma term_anti (q a t t' : ℝ) (ha : 0 ≤ a) (htt : t ≤ t') :
    max (q - a * t') 0 ≤ max (q - a * t) 0 := by
  have : a * t ≤ a * t' := mul_le_mul_of_nonneg_left htt ha
  exact max_le_max (by linarith) le_rfl

/-! ### Demand and threshold -/

section demand
variable (pτ : ℝ) (q E : Fin n → ℝ)

lemma demand_cont : Continuous (wfDemand pτ q E) := by
  unfold wfDemand
  exact continuous_finsetSum _ (fun i _ => by fun_prop)

lemma demand_anti (hpτ : 0 < pτ) (hE : ∀ i, 0 < E i) {t t' : ℝ} (h : t ≤ t') :
    wfDemand pτ q E t' ≤ wfDemand pτ q E t := by
  unfold wfDemand
  exact Finset.sum_le_sum (fun i _ => term_anti _ _ _ _ (div_nonneg (hE i).le hpτ.le) h)

lemma demand_zero (hq : ∀ i, 0 ≤ q i) : wfDemand pτ q E 0 = ∑ i, q i := by
  unfold wfDemand
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_zero, sub_zero, max_eq_left (hq i)]

lemma threshold_spec (hpτ : 0 < pτ) (hq : ∀ i, 0 ≤ q i) (hE : ∀ i, 0 < E i) (Q : ℝ)
    (h0 : 0 ≤ Q) (hT : Q ≤ ∑ i, q i) :
    0 ≤ wfThreshold pτ q E Q ∧ wfDemand pτ q E (wfThreshold pτ q E Q) = Q := by
  set A : Set ℝ := {t | 0 ≤ t ∧ wfDemand pτ q E t ≤ Q} with hA
  have hcont := demand_cont pτ q E
  have Acl : IsClosed A :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le hcont continuous_const)
  have Abdd : BddBelow A := ⟨0, fun t ht => ht.1⟩
  set t0 := ∑ i, pτ * q i / E i
  have hAne : A.Nonempty := by
    refine ⟨t0, Finset.sum_nonneg (fun i _ => div_nonneg (mul_nonneg hpτ.le (hq i)) (hE i).le), ?_⟩
    have : wfDemand pτ q E t0 = 0 := by
      unfold wfDemand
      refine Finset.sum_eq_zero (fun i _ => max_eq_right ?_)
      have h1 : pτ * q i / E i ≤ t0 :=
        Finset.single_le_sum (f := fun j => pτ * q j / E j)
          (fun j _ => div_nonneg (mul_nonneg hpτ.le (hq j)) (hE j).le) (Finset.mem_univ i)
      have h2 : E i / pτ * (pτ * q i / E i) = q i := by
        field_simp [(hE i).ne', hpτ.ne']
      have h3 : E i / pτ * (pτ * q i / E i) ≤ E i / pτ * t0 :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg (hE i).le hpτ.le)
      linarith
    rw [this]; exact h0
  have hmem : wfThreshold pτ q E Q ∈ A := Acl.csInf_mem hAne Abdd
  refine ⟨hmem.1, le_antisymm hmem.2 ?_⟩
  by_contra hlt
  push Not at hlt
  set t := wfThreshold pτ q E Q with ht
  have htpos : 0 < t := by
    rcases lt_or_eq_of_le hmem.1 with h | h
    · exact h
    · exfalso; rw [← h, demand_zero pτ q E hq] at hlt; linarith
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuous_iff.1 hcont t (Q - wfDemand pτ q E t) (by linarith)
  set s := max 0 (t - δ / 2)
  have hs : s < t := max_lt htpos (by linarith)
  have hsA : s ∈ A := by
    refine ⟨le_max_left _ _, ?_⟩
    have hd : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have := le_max_right 0 (t - δ / 2); linarith
      · linarith
    have := hδc s hd
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.2]
  have h1 := csInf_le Abdd hsA
  have h2 : t = sInf A := rfl
  linarith

lemma demand_eq_termwise (hpτ : 0 < pτ) (hE : ∀ i, 0 < E i) {t t' : ℝ}
    (h : wfDemand pτ q E t = wfDemand pτ q E t') (i : Fin n) :
    max (q i - E i / pτ * t) 0 = max (q i - E i / pτ * t') 0 := by
  have ha : ∀ j, 0 ≤ E j / pτ := fun j => div_nonneg (hE j).le hpτ.le
  rcases le_total t t' with htt | htt
  · have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun j => max (q j - E j / pτ * t') 0) (g := fun j => max (q j - E j / pτ * t) 0)
      (fun j _ => term_anti _ _ _ _ (ha j) htt)).1 (by unfold wfDemand at h; exact h.symm) i
      (Finset.mem_univ i)
    exact this.symm
  · exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun j => max (q j - E j / pτ * t) 0) (g := fun j => max (q j - E j / pτ * t') 0)
      (fun j _ => term_anti _ _ _ _ (ha j) htt)).1 (by unfold wfDemand at h; exact h) i
      (Finset.mem_univ i)

end demand

/-! ### Generic mechanism facts -/

lemma tq (s : State n) : s.totalQ = ∑ i, s.q i := rfl

lemma totalQ_eq (F : Mechanism n) (h9 : AssumptionA9 F) (s : State n) (Q : ℝ) (h0 : 0 ≤ Q)
    (hT : Q ≤ s.totalQ) : (F Q s).totalQ = s.totalQ - Q := by
  have h := (h9 s Q h0 hT).2.2
  simp only [Mechanism.x, Finset.sum_sub_distrib] at h
  unfold State.totalQ; linarith

lemma F_zero_q (F : Mechanism n) (h9 : AssumptionA9 F) (s : State n) (i : Fin n) :
    (F 0 s).q i = s.q i := by
  have hT : (0:ℝ) ≤ s.totalQ := Finset.sum_nonneg (fun j _ => s.property.1 j)
  obtain ⟨_, hb, hsum⟩ := h9 s 0 le_rfl hT
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hb j).1)).1 hsum i (Finset.mem_univ i)
  simp only [Mechanism.x] at this; linarith

lemma F_total_q (F : Mechanism n) (h9 : AssumptionA9 F) (s : State n) (i : Fin n) :
    (F s.totalQ s).q i = 0 := by
  have hT : (0:ℝ) ≤ s.totalQ := Finset.sum_nonneg (fun j _ => s.property.1 j)
  obtain ⟨_, hb, hsum⟩ := h9 s s.totalQ hT le_rfl
  have h2 : ∑ j, (s.q j - F.x s s.totalQ j) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]; unfold State.totalQ; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by linarith [(hb j).2])).1 h2 i
    (Finset.mem_univ i)
  simp only [Mechanism.x] at this; linarith

lemma lev_scal (pτ q E Λ : ℝ) (hp : 0 < pτ) (hE : 0 < E) :
    q - E / pτ * Λ = E / pτ * (pτ * q / E - Λ) := by
  field_simp

/-! ### The water-filling mechanism satisfies A.9–A.11 -/

section wf
variable (pτ : ℝ) (hpτ : 0 < pτ)

lemma wf_q (Q : ℝ) (s : State n) (i : Fin n) :
    (wfMech pτ hpτ Q s).q i = s.q i - wfAlloc pτ s.q s.E Q i := rfl

lemma wf_E (Q : ℝ) (s : State n) : (wfMech pτ hpτ Q s).E = s.E := rfl

lemma wf_x (Q : ℝ) (s : State n) (i : Fin n) :
    (wfMech pτ hpτ).x s Q i = wfAlloc pτ s.q s.E Q i := by
  simp only [Mechanism.x, wf_q]; ring

lemma wfA9 : AssumptionA9 (wfMech (n := n) pτ hpτ) := by
  intro s Q h0 hT
  obtain ⟨ht0, htQ⟩ := threshold_spec pτ s.q s.E hpτ s.property.1 s.property.2 Q h0 hT
  refine ⟨rfl, fun i => ?_, ?_⟩
  · rw [wf_x]; unfold wfAlloc
    have : 0 ≤ s.E i / pτ * wfThreshold pτ s.q s.E Q :=
      mul_nonneg (div_nonneg (s.property.2 i).le hpτ.le) ht0
    exact ⟨le_max_right _ _, max_le (by linarith) (s.property.1 i)⟩
  · simp only [wf_x]; exact htQ

lemma thr_after (s : State n) (Q1 Q2 : ℝ) (h1 : 0 ≤ Q1) (h2 : 0 ≤ Q2)
    (hT : Q1 + Q2 ≤ s.totalQ) :
    wfThreshold pτ (wfMech pτ hpτ Q1 s).q s.E Q2 = wfThreshold pτ s.q s.E (Q1 + Q2) := by
  obtain ⟨ht0, htQ⟩ := threshold_spec pτ s.q s.E hpτ s.property.1 s.property.2 Q1 h1
    (by rw [← tq s]; linarith)
  have ha : ∀ i, 0 ≤ s.E i / pτ := fun i => div_nonneg (s.property.2 i).le hpτ.le
  have key : ∀ t, 0 ≤ t → (wfDemand pτ (wfMech pτ hpτ Q1 s).q s.E t ≤ Q2 ↔
      wfDemand pτ s.q s.E t ≤ Q1 + Q2) := by
    intro t _
    rcases le_total t (wfThreshold pτ s.q s.E Q1) with htt | htt
    · have : wfDemand pτ (wfMech pτ hpτ Q1 s).q s.E t =
          wfDemand pτ s.q s.E t - wfDemand pτ s.q s.E (wfThreshold pτ s.q s.E Q1) := by
        unfold wfDemand; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [wf_q]; exact term_split _ _ _ _ (ha i) htt
      rw [this, htQ]; constructor <;> intro h <;> linarith
    · have : wfDemand pτ (wfMech pτ hpτ Q1 s).q s.E t = 0 := by
        unfold wfDemand
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [wf_q]; exact term_zero _ _ _ _ (ha i) htt
      have hd := demand_anti pτ s.q s.E hpτ s.property.2 htt
      rw [htQ] at hd
      rw [this]; constructor <;> intro _ <;> linarith
  unfold wfThreshold
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right (fun ht => key t ht)

lemma wfA10 : AssumptionA10 (wfMech (n := n) pτ hpτ) := by
  intro s Q1 Q2 h1 h2 hT
  have hth := thr_after pτ hpτ s Q1 Q2 h1 h2 hT
  obtain ⟨ht0, htQ⟩ := threshold_spec pτ s.q s.E hpτ s.property.1 s.property.2 Q1 h1
    (by rw [← tq s]; linarith)
  have hle : wfThreshold pτ s.q s.E (Q1 + Q2) ≤ wfThreshold pτ s.q s.E Q1 := by
    apply csInf_le ⟨0, fun t ht => ht.1⟩
    exact ⟨ht0, by rw [htQ]; linarith⟩
  apply Subtype.ext
  apply Prod.ext
  · funext i
    show s.q i - max (s.q i - s.E i / pτ * wfThreshold pτ s.q s.E (Q1 + Q2)) 0 =
      (wfMech pτ hpτ Q1 s).q i - max ((wfMech pτ hpτ Q1 s).q i - (wfMech pτ hpτ Q1 s).E i / pτ *
        wfThreshold pτ (wfMech pτ hpτ Q1 s).q (wfMech pτ hpτ Q1 s).E Q2) 0
    rw [wf_E, hth, wf_q]
    have := term_split (s.q i) (s.E i / pτ) _ _ (div_nonneg (s.property.2 i).le hpτ.le) hle
    unfold wfAlloc; linarith
  · rfl

lemma lam_lt_iff (hp : 0 < pτ) (s : State n) (i j : Fin n) :
    s.lam pτ i < s.lam pτ j ↔ s.q i * s.E j < s.q j * s.E i := by
  have hEi : 0 < s.E i := s.property.2 i
  have hEj : 0 < s.E j := s.property.2 j
  unfold State.lam
  rw [div_lt_div_iff₀ hEi hEj]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

lemma wfA11 : AssumptionA11 pτ (wfMech (n := n) pτ hpτ) := by
  intro s
  have hev : ∀ i, ∀ᶠ Q in 𝓝[>] (0:ℝ), i ∉ s.maxSet pτ → (wfMech pτ hpτ).x s Q i = 0 := by
    intro i
    by_cases hi : i ∈ s.maxSet pτ
    · exact Filter.Eventually.of_forall (fun _ h => absurd hi h)
    · obtain ⟨j, hj⟩ : ∃ j, ¬ s.lam pτ j ≤ s.lam pτ i := by
        simpa [State.maxSet] using hi
      push Not at hj
      have hEi : 0 < s.E i := s.property.2 i
      have hEj : 0 < s.E j := s.property.2 j
      have hqi : 0 ≤ s.q i := s.property.1 i
      have hij := (lam_lt_iff pτ hpτ s i j).1 hj
      set c := s.q j - s.E j / pτ * (pτ * s.q i / s.E i) with hc
      have hcpos : 0 < c := by
        have : c = (s.q j * s.E i - s.q i * s.E j) / s.E i := by
          rw [hc]; field_simp
        rw [this]; exact div_pos (by linarith) hEi
      have hcT : c ≤ s.totalQ := by
        have h1 : 0 ≤ s.E j / pτ * (pτ * s.q i / s.E i) :=
          mul_nonneg (div_nonneg hEj.le hpτ.le) (div_nonneg (mul_nonneg hpτ.le hqi) hEi.le)
        have h2 : s.q j ≤ s.totalQ :=
          Finset.single_le_sum (f := fun k => s.q k) (fun k _ => s.property.1 k) (Finset.mem_univ j)
        linarith
      filter_upwards [Ioo_mem_nhdsGT hcpos] with Q hQ _
      rw [wf_x]
      obtain ⟨ht0, htQ⟩ := threshold_spec pτ s.q s.E hpτ s.property.1 s.property.2 Q hQ.1.le
        (by rw [← tq s]; linarith [hQ.2])
      unfold wfAlloc
      apply max_eq_right
      by_contra hcon
      push Not at hcon
      set t := wfThreshold pτ s.q s.E Q with ht
      have hti : t < pτ * s.q i / s.E i := by
        rw [lt_div_iff₀ hEi]
        have h' : s.E i / pτ * t < s.q i := by linarith
        have h3 := mul_lt_mul_of_pos_left h' hpτ
        have e : pτ * (s.E i / pτ * t) = s.E i * t := by field_simp
        rw [e] at h3; linarith [mul_comm t (s.E i)]
      have hjterm : s.q j - s.E j / pτ * t ≤ wfDemand pτ s.q s.E t :=
        le_trans (le_max_left _ _) (Finset.single_le_sum (f := fun k => max (s.q k - s.E k / pτ * t) 0)
          (fun k _ => le_max_right _ _) (Finset.mem_univ j))
      have : s.E j / pτ * t < s.E j / pτ * (pτ * s.q i / s.E i) :=
        mul_lt_mul_of_pos_left hti (div_pos hEj hpτ)
      linarith [hQ.2]
  have := Filter.eventually_all.2 hev
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 this
  exact ⟨u, hu, fun Q h0 hQ i hi => hsub ⟨h0, hQ⟩ i hi⟩

end wf

end RBADL_MECH3

open RiskBasedADL RBADL_MECH3 in
theorem solution (n : ℕ) (pτ : ℝ) (hpτ : 0 < pτ) :
    (AssumptionA9 (wfMech (n := n) pτ hpτ) ∧ AssumptionA10 (wfMech (n := n) pτ hpτ) ∧
      AssumptionA11 pτ (wfMech (n := n) pτ hpτ)) ∧
    ∀ F : Mechanism n, (AssumptionA9 F ∧ AssumptionA10 F ∧ AssumptionA11 pτ F) ↔
      ∀ (s : State n) (Q : ℝ), 0 ≤ Q → Q ≤ s.totalQ → F Q s = wfMech pτ hpτ Q s := by
  have h9w := wfA9 (n := n) pτ hpτ
  refine ⟨⟨h9w, wfA10 pτ hpτ, wfA11 pτ hpτ⟩, fun F => ⟨fun ⟨h9, h10, h11⟩ => ?_, fun hco => ?_⟩⟩
  · intro s Q h0 hT
    apply Subtype.ext; apply Prod.ext
    · funext i
      show (F Q s).q i = (wfMech pτ hpτ Q s).q i
      rcases eq_or_lt_of_le h0 with hQ0 | hQ0
      · subst hQ0; rw [F_zero_q F h9, F_zero_q _ h9w]
      rcases eq_or_lt_of_le hT with hQT | hQT
      · rw [hQT, F_total_q F h9, F_total_q _ h9w]
      set Λ := (F Q s).maxLam pτ with hΛ
      have hEF : (F Q s).E = s.E := (h9 s Q h0 hT).1
      have hform : ∀ k, (F Q s).q k = s.q k - max (s.q k - s.E k / pτ * Λ) 0 := by
        intro k
        have hEk : 0 < s.E k := s.property.2 k
        rw [lev_scal pτ (s.q k) (s.E k) Λ hpτ hEk]
        by_cases hk : s.lam pτ k < Λ
        · have hx := claim1_below_threshold_untouched pτ hpτ F h9 h10 h11 s Q hQ0 hQT k hk
          simp only [Mechanism.x] at hx
          have hneg : s.E k / pτ * (pτ * s.q k / s.E k - Λ) < 0 :=
            mul_neg_of_pos_of_neg (div_pos hEk hpτ) (by unfold State.lam at hk; linarith)
          rw [max_eq_right hneg.le]; linarith
        · push Not at hk
          have hl := claim2_above_threshold_equalized pτ hpτ F h9 h10 h11 s Q hQ0 hQT k hk
          have hnn : 0 ≤ s.E k / pτ * (pτ * s.q k / s.E k - Λ) :=
            mul_nonneg (div_nonneg hEk.le hpτ.le) (by unfold State.lam at hk; linarith)
          rw [max_eq_left hnn]
          unfold State.lam at hl
          rw [hEF, ← hΛ] at hl
          rw [← hl]; field_simp; ring
      have hG : wfDemand pτ s.q s.E Λ = Q := by
        have hsum := (h9 s Q h0 hT).2.2
        unfold wfDemand; rw [← hsum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [Mechanism.x]; rw [hform k]; ring
      obtain ⟨_, htQ⟩ := threshold_spec pτ s.q s.E hpτ s.property.1 s.property.2 Q h0 hT
      rw [hform i, wf_q]; unfold wfAlloc
      rw [demand_eq_termwise pτ s.q s.E hpτ s.property.2 (hG.trans htQ.symm) i]
    · exact (h9 s Q h0 hT).1
  · refine ⟨?_, ?_, ?_⟩
    · intro s Q h0 hT
      have e := hco s Q h0 hT
      have hx : ∀ i, F.x s Q i = (wfMech pτ hpτ).x s Q i := fun i => by
        simp only [Mechanism.x, e]
      simp only [hx, e]; exact h9w s Q h0 hT
    · intro s Q1 Q2 h1 h2 hT
      have hT1 : Q1 ≤ s.totalQ := by linarith
      have e1 := hco s Q1 h1 hT1
      have tot := totalQ_eq _ h9w s Q1 h1 hT1
      rw [hco s (Q1 + Q2) (by linarith) hT, e1,
        hco (wfMech pτ hpτ Q1 s) Q2 h2 (by rw [tot]; linarith)]
      exact wfA10 pτ hpτ s Q1 Q2 h1 h2 hT
    · intro s
      obtain ⟨δ, hδ, hw⟩ := wfA11 pτ hpτ s
      rcases eq_or_lt_of_le (Finset.sum_nonneg (fun i _ => s.property.1 i) : (0:ℝ) ≤ s.totalQ)
        with hT | hT
      · refine ⟨1, one_pos, fun Q _ _ i hi => absurd ?_ hi⟩
        have hq0 : ∀ k, s.q k = 0 := fun k =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => s.property.1 j)).1 hT.symm k
            (Finset.mem_univ k)
        intro j; unfold State.lam; rw [hq0, hq0]; simp
      · refine ⟨min δ s.totalQ, lt_min hδ hT, fun Q h0 hQ i hi => ?_⟩
        have e := hco s Q h0.le (le_trans hQ.le (min_le_right _ _))
        have := hw Q h0 (lt_of_lt_of_le hQ (min_le_left _ _)) i hi
        simp only [Mechanism.x, e] at this ⊢; exact this
