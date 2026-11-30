-- Prove2me | solution 1 for MetricMatchingDistortion.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:47:06.844524+00:00
-- url     : https://prove2.me/submissions/529221a9-b3c4-415d-9e81-11138c72ba22

import Theorems.hex_7f.hex_30.Thm_MetricMatchingDistortion_eq_5
import Theorems.hex_b9.hex_cd.Thm_MetricMatchingDistortion_lemma_3_1
import Theorems.hex_81.hex_05.Thm_MetricMatchingDistortion_lemma_3_2
import Theorems.hex_d3.hex_20.Thm_MetricMatchingDistortion_ps_mass
import Definitions.hex_2b.hex_4f.Def_MetricMatchingDistortion_HasDistortionO

open MetricMatchingDistortion

namespace MMDMain

open Finset

/-- A lottery over permutations realizing a perfect fractional matching (Birkhoff–von Neumann). -/
noncomputable def lottery {n : ℕ} (M : Fin n → Fin n → ℝ) : PMF (Equiv.Perm (Fin n)) :=
  open Classical in
  if h : ∃ μ : PMF (Equiv.Perm (Fin n)),
      ∀ a b, M a b = ∑ π, (μ π).toReal * (if π a = b then (1 : ℝ) else 0) then h.choose
  else PMF.pure 1

lemma exists_lottery {n : ℕ} (M : Fin n → Fin n → ℝ) (hM : IsPerfectFractionalMatching M) :
    ∃ μ : PMF (Equiv.Perm (Fin n)),
      ∀ a b, M a b = ∑ π, (μ π).toReal * (if π a = b then (1 : ℝ) else 0) := by
  have hDS : Matrix.of M ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    exact ⟨hM.1, hM.2.1, hM.2.2⟩
  obtain ⟨w, hw0, hw1, hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hDS
  have hsum : ∑ π, ENNReal.ofReal (w π) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun π _ => hw0 π), hw1, ENNReal.ofReal_one]
  refine ⟨PMF.ofFintype (fun π => ENNReal.ofReal (w π)) hsum, fun a b => ?_⟩
  have h := congrFun (congrFun hw a) b
  rw [Matrix.of_apply] at h
  rw [← h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 π)]
  simp [Matrix.smul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

lemma lottery_spec {n : ℕ} (M : Fin n → Fin n → ℝ) (hM : IsPerfectFractionalMatching M) :
    ∀ a b, M a b = ∑ π, ((lottery M) π).toReal * (if π a = b then (1 : ℝ) else 0) := by
  have h := exists_lottery M hM
  unfold lottery
  classical
  rw [dif_pos h]
  exact h.choose_spec

lemma lottery_cost {n : ℕ} (M : Fin n → Fin n → ℝ) (hM : IsPerfectFractionalMatching M)
    (d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) :
    ∑ π, ((lottery M) π).toReal * matchingCost π d = fracCost M d := by
  have hs := lottery_spec M hM
  unfold fracCost matchingCost
  have h1 : ∀ a, ∑ b, M a b * d (Sum.inl a) (Sum.inr b) =
      ∑ π, ((lottery M) π).toReal * d (Sum.inl a) (Sum.inr (π a)) := by
    intro a
    simp_rw [hs a, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_eq_single (π a)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp_rw [h1, Finset.mul_sum]
  exact Finset.sum_comm

/-- A selection rule for Algorithm 2: propose some admissible merge if one exists. -/
noncomputable def theRule {n : ℕ} (rk : Ranking n) : SelectionRule n := fun rep =>
  open Classical in
  if h : ∃ p : Fin n × Fin n, ValidMerge rk rep p.1 p.2 then some h.choose else none

lemma theRule_spec {n : ℕ} (rk : Ranking n) : IsSelectionRule rk (theRule rk) := by
  intro rep ⟨r, r', hov⟩
  have hex : ∃ p : Fin n × Fin n, ValidMerge rk rep p.1 p.2 := by
    rcases le_total (clusterOf rep r').card (clusterOf rep r).card with h | h
    · exact ⟨(r, r'), hov, h⟩
    · refine ⟨(r', r), ⟨Ne.symm hov.1, hov.2.2.1, hov.2.1, ?_⟩, h⟩
      rw [Finset.inter_comm]; exact hov.2.2.2
  refine ⟨hex.choose.1, hex.choose.2, ?_, hex.choose_spec⟩
  unfold theRule
  classical
  rw [dif_pos hex]

/-- `γ = (1 - θ)/2`. -/
noncomputable def gam : ℝ := (1 - theta) / 2

lemma theta_pos : 0 < theta := by
  unfold theta; exact Real.logb_pos (by norm_num) (by norm_num)

lemma theta_lt_one : theta < 1 := by
  unfold theta
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

lemma logb43 : Real.logb 4 3 = (1 + theta) / 2 := by
  unfold theta Real.logb
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [h4, h32]
  field_simp
  ring

/-- The mechanism: RandRepPartition, PS prefix to time `1 - n^γ/n`, completion, BvN lottery. -/
noncomputable def mech : Mechanism := fun n rk =>
  if h : n = 0 then PMF.pure 1 else
    haveI : NeZero n := ⟨h⟩
    (randRepPartition rk (theRule rk)).bind fun c =>
      lottery ((lemma_3_1 n).choose (psAlloc rk (1 - (n : ℝ) ^ gam / n)) c)

lemma bind_toReal {α β : Type*} [Fintype α] (μ : PMF α) (f : α → PMF β) (b : β) :
    ((μ.bind f) b).toReal = ∑ a, (μ a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp_rw [ENNReal.toReal_mul]
  · intro a _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

lemma arith (N : ℝ) (hN : 1 ≤ N) :
    (N - N ^ gam) / N ^ gam + 2 * N ^ gam * N ^ theta ≤ 3 * N ^ Real.logb 4 3 := by
  have hN0 : 0 < N := by linarith
  have hk : 0 < N ^ gam := Real.rpow_pos_of_pos hN0 _
  have e1 : N / N ^ gam = N ^ Real.logb 4 3 := by
    rw [show N / N ^ gam = N ^ (1 - gam) by rw [Real.rpow_sub hN0, Real.rpow_one], logb43]
    unfold gam; ring_nf
  have e2 : N ^ gam * N ^ theta = N ^ Real.logb 4 3 := by
    rw [← Real.rpow_add hN0, logb43]; unfold gam; ring_nf
  have h1 : (N - N ^ gam) / N ^ gam ≤ N / N ^ gam := by
    apply div_le_div_of_nonneg_right _ hk.le; linarith
  nlinarith [h1, e1, e2]

end MMDMain

open MMDMain in
theorem solution : ∃ A : Mechanism, HasDistortionO A fun n => (n : ℝ) ^ Real.logb 4 3 := by
  refine ⟨mech, 3, fun n hn rk d hd πstar => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  set N : ℝ := (n : ℝ) with hNdef
  have hN : 1 ≤ N := by rw [hNdef]; exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  set k : ℝ := N ^ gam with hkdef
  have hk0 : 0 < k := Real.rpow_pos_of_pos hN0 _
  have hgam1 : gam ≤ 1 := by unfold gam; linarith [theta_pos]
  have hkn : k ≤ N := by
    calc k = N ^ gam := rfl
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN hgam1
      _ = N := Real.rpow_one N
  set complete := (lemma_3_1 n).choose with hcdef
  have hcomplete : IsClusterCompletion complete := (lemma_3_1 n).choose_spec
  set X := psAlloc rk (1 - k / N) with hXdef
  have hX : IsPartialFractionalMatching X := by
    have hk' : k / N ≤ 1 := (div_le_one hN0).2 hkn
    have := ((ps_mass n rk).1 (1 - k / N) (by linarith) (by linarith [div_pos hk0 hN0])).1
    exact this
  have hbal := (lemma_3_2 n rk (theRule rk) (theRule_spec rk)).1
  set μ := randRepPartition rk (theRule rk) with hμdef
  have hmech : mech n rk = μ.bind fun c => lottery (complete X c) := by
    simp only [mech, dif_neg hn0]; rfl
  -- expected cost = average of fractional costs
  have hE : expectedCost mech n rk d = ∑ c, (μ c).toReal * fracCost (complete X c) d := by
    unfold expectedCost
    rw [hmech]
    simp_rw [bind_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    by_cases hc : μ c = 0
    · simp [hc]
    · have hsupp : c ∈ μ.support := (PMF.mem_support_iff _ _).2 hc
      rw [lottery_cost _ ((hcomplete X c hX (hbal c hsupp)).1) d]
  have h5 := eq_5 n rk (theRule rk) (theRule_spec rk) complete hcomplete k hk0 hkn d hd πstar
  have hOPT : 0 ≤ matchingCost πstar d := by
    unfold matchingCost
    exact Finset.sum_nonneg fun a _ => hd.1.1 _ _
  rw [hE]
  calc ∑ c, (μ c).toReal * fracCost (complete X c) d
      ≤ ((N - k) / k + 2 * k * N ^ theta) * matchingCost πstar d := h5
    _ ≤ (3 * N ^ Real.logb 4 3) * matchingCost πstar d := by
        apply mul_le_mul_of_nonneg_right _ hOPT
        have := arith N hN
        rw [← hkdef] at this
        linarith
    _ = 3 * (fun n : ℕ => (n : ℝ) ^ Real.logb 4 3) n * matchingCost πstar d := by rfl
