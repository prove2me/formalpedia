-- Prove2me | solution 1 for BorkarMeynODE.Tapering.scaled_flows_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T20:53:28.760409+00:00
-- url     : https://prove2.me/submissions/16fa2af0-2a34-478e-84c5-db354b0f8a97

import Mathlib
import Definitions.hex_75.hex_05.Def_BorkarMeynODE_Tapering_ODEStability
import Definitions.hex_f7.hex_d7.Def_BorkarMeynODE_Tapering_AssumptionA1
import Definitions.hex_3c.hex_8d.Def_BorkarMeynODE_Tapering_Stepsizes
import Definitions.hex_eb.hex_0f.Def_BorkarMeynODE_Tapering_TimeGrid
import Definitions.hex_3e.hex_1b.Def_BorkarMeynODE_Tapering_ScaledInterpolation
import Definitions.hex_a7.hex_3f.Def_BorkarMeynODE_Tapering_FlowsOnBlocks

open Filter Topology BorkarMeynODE.Tapering

noncomputable section Aux2864

variable {d : ℕ} {a : ℕ → ℝ} {T : ℝ}

lemma timeGrid_succ (n : ℕ) : timeGrid a (n + 1) = timeGrid a n + a n := by
  simp [timeGrid, Finset.sum_range_succ]

lemma timeGrid_zero : timeGrid a 0 = 0 := by simp [timeGrid]

lemma timeGrid_nonneg (ha : ∀ n, 0 < a n) (n : ℕ) : 0 ≤ timeGrid a n := by
  unfold timeGrid
  exact Finset.sum_nonneg fun i _ => (ha i).le

lemma timeGrid_strictMono (ha : ∀ n, 0 < a n) : StrictMono (timeGrid a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [timeGrid_succ]
  linarith [ha n]

lemma stepsize_pos_and_tendsto (ha : TaperingStepsize a ∨ BoundedStepsize a) :
    (∀ n, 0 < a n) ∧ Tendsto (fun n => timeGrid a n) atTop atTop := by
  rcases ha with hTS | hBS
  · obtain ⟨hpos, hnsum, -⟩ := hTS
    have hpos' : ∀ n, 0 < a n := fun n => (hpos n).1
    refine ⟨hpos', ?_⟩
    have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (f := a) (fun n => (hpos' n).le)).mp hnsum
    exact h
  · obtain ⟨αlo, αhi, hlo, -, -, hbounds⟩ := hBS
    have hpos' : ∀ n, 0 < a n := fun n => lt_of_lt_of_le hlo (hbounds n).1
    refine ⟨hpos', ?_⟩
    apply tendsto_atTop_atTop.mpr
    intro b
    have hge : ∀ n : ℕ, (n : ℝ) * αlo ≤ timeGrid a n := by
      intro n
      unfold timeGrid
      calc (n : ℝ) * αlo = ∑ _i ∈ Finset.range n, αlo := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range n, a i := by
            apply Finset.sum_le_sum
            intro i _
            exact (hbounds i).1
    obtain ⟨N, hN⟩ := exists_nat_gt (b / αlo)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (N : ℝ) * αlo ≤ (n : ℝ) * αlo := by
      apply mul_le_mul_of_nonneg_right _ hlo.le
      exact_mod_cast hn
    have h2 : b < (N : ℝ) * αlo := by
      rw [div_lt_iff₀ hlo] at hN
      linarith
    exact le_trans h2.le (le_trans h1 (hge n))

lemma stepsize_le_one (ha : TaperingStepsize a ∨ BoundedStepsize a) :
    (∀ n, a n ≤ 1) := by
  rcases ha with hTS | hBS
  · exact fun n => (hTS.1 n).2
  · obtain ⟨αlo, αhi, -, -, hhi, hbounds⟩ := hBS
    exact fun n => le_trans (hbounds n).2 hhi.le

lemma exists_timeGrid_gt (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (t : ℝ) :
    ∃ N : ℕ, t < timeGrid a N := by
  obtain ⟨N, hN⟩ := (hsum.eventually (eventually_gt_atTop t)).exists
  exact ⟨N, hN⟩

/-- Finiteness of `{k | timeGrid a k ≤ t}`. -/
lemma grid_set_finite (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (t : ℝ) :
    {k : ℕ | timeGrid a k ≤ t}.Finite := by
  obtain ⟨N, hN⟩ := exists_timeGrid_gt hsum t
  apply Set.Finite.subset (Set.finite_le_nat N)
  intro k hk
  simp only [Set.mem_setOf_eq] at hk ⊢
  by_contra hgt
  have hle : N ≤ k := by omega
  have hmono := (timeGrid_strictMono ha).monotone hle
  linarith [hk, hN, hmono]

lemma gridIndex_spec (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (t : ℝ) (ht : 0 ≤ t) :
    timeGrid a (gridIndex a t) ≤ t ∧ t < timeGrid a (gridIndex a t + 1) ∧
      (∀ k : ℕ, timeGrid a k ≤ t → k ≤ gridIndex a t) := by
  have hfin := grid_set_finite ha hsum t
  have hne : {k : ℕ | timeGrid a k ≤ t}.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [Set.mem_setOf_eq, timeGrid_zero]
    exact ht
  have hmem : gridIndex a t ∈ {k : ℕ | timeGrid a k ≤ t} := hne.csSup_mem hfin
  have hle1 : timeGrid a (gridIndex a t) ≤ t := hmem
  have hle2 : ∀ k : ℕ, timeGrid a k ≤ t → k ≤ gridIndex a t := by
    intro k hk
    exact le_csSup hfin.bddAbove hk
  refine ⟨hle1, ?_, hle2⟩
  by_contra hnot
  have hle := hle2 (gridIndex a t + 1) (le_of_not_gt hnot)
  omega

lemma gridInterp_at_grid (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop)
    {y : ℕ → EuclideanSpace ℝ (Fin d)} (n : ℕ) :
    gridInterp a y (timeGrid a n) = y n := by
  have ht : 0 ≤ timeGrid a n := timeGrid_nonneg ha n
  obtain ⟨h1, -, hmax⟩ := gridIndex_spec ha hsum (timeGrid a n) ht
  have hn : gridIndex a (timeGrid a n) = n := by
    have hle := hmax n le_rfl
    apply le_antisymm _ hle
    -- gridIndex ≤ n: if n < gridIndex then timeGrid n < timeGrid gridIndex ≤ timeGrid n, contradiction
    by_contra hnot
    have hlt : n < gridIndex a (timeGrid a n) := by omega
    have h1 := (timeGrid_strictMono ha) hlt
    linarith
  unfold gridInterp
  rw [hn]
  simp

lemma gridInterp_norm_le (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop)
    {y : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 ≤ t) :
    ‖gridInterp a y t‖ ≤ max ‖y (gridIndex a t)‖ ‖y (gridIndex a t + 1)‖ := by
  have hspec := gridIndex_spec ha hsum t ht
  obtain ⟨hlo, hhi, -⟩ := hspec
  set n := gridIndex a t with hn
  set θ : ℝ := (t - timeGrid a n) / a n with hθ
  have han : 0 < a n := ha n
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    apply div_nonneg _ han.le
    linarith
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one han]
    have : t ≤ timeGrid a (n + 1) := hhi.le
    rw [timeGrid_succ] at this
    linarith
  have heq : gridInterp a y t = (1 - θ) • y n + θ • y (n + 1) := by
    unfold gridInterp
    rw [← hn, hθ]
    module
  rw [heq]
  calc ‖(1 - θ) • y n + θ • y (n + 1)‖
      ≤ ‖(1 - θ) • y n‖ + ‖θ • y (n + 1)‖ := norm_add_le _ _
    _ = (1 - θ) * ‖y n‖ + θ * ‖y (n + 1)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - θ), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * max ‖y n‖ ‖y (n + 1)‖ + θ * max ‖y n‖ ‖y (n + 1)‖ := by
        gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
    _ = max ‖y n‖ ‖y (n + 1)‖ := by ring

lemma blockTime_zero : blockTime a T 0 = 0 := by simp [blockTime, blockIndex, timeGrid]

lemma blockIndex_spec (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T) :
    ∀ j : ℕ, blockIndex a T (j + 1) ∈ {k : ℕ | blockTime a T j + T < timeGrid a k} ∧
      (∀ k : ℕ, blockTime a T j + T < timeGrid a k → blockIndex a T (j + 1) ≤ k) := by
  intro j
  have hne : {k : ℕ | blockTime a T j + T < timeGrid a k}.Nonempty := by
    obtain ⟨N, hN⟩ := exists_timeGrid_gt hsum (blockTime a T j + T)
    exact ⟨N, hN⟩
  have hmem := Nat.sInf_mem (s := {k : ℕ | blockTime a T j + T < timeGrid a k}) hne
  refine ⟨hmem, fun k hk => ?_⟩
  exact Nat.sInf_le hk

lemma blockTime_succ_gt (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T) (j : ℕ) :
    blockTime a T j + T < blockTime a T (j + 1) := by
  have h := (blockIndex_spec ha hsum hT j).1
  exact h

lemma blockTime_succ_le (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T)
    (ha1 : ∀ n, a n ≤ 1) (j : ℕ) :
    blockTime a T (j + 1) ≤ blockTime a T j + T + 1 := by
  -- Let m = blockIndex (j+1). m ≥ 1 since timeGrid 0 = 0 ≤ blockTime j + T (both terms ≥0? blockTime j ≥0)
  set m := blockIndex a T (j + 1) with hm
  have hbtj : 0 ≤ blockTime a T j := timeGrid_nonneg ha _
  have hmpos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hmem := (blockIndex_spec ha hsum hT j).1
    have hmem2 : blockTime a T j + T < timeGrid a m := by
      have := hmem
      rw [← hm] at this
      exact this
    rw [hm0, timeGrid_zero] at hmem2
    linarith
  -- minimality: m - 1 ∉ set
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hmin := (blockIndex_spec ha hsum hT j).2 (m - 1)
  have hnot : ¬ (blockTime a T j + T < timeGrid a (m - 1)) := by
    intro hlt
    have := hmin hlt
    omega
  have hle : timeGrid a (m - 1) ≤ blockTime a T j + T := le_of_not_gt hnot
  have hsucc : m - 1 + 1 = m := by omega
  have hstep : timeGrid a m = timeGrid a (m - 1) + a (m - 1) := by
    conv_lhs => rw [← hsucc]
    exact timeGrid_succ _
  unfold blockTime at *
  rw [hm] at *
  linarith [ha1 (m - 1)]

lemma blockTime_mono (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T) :
    StrictMono (fun j => blockTime a T j) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := blockTime_succ_gt ha hsum hT j
  linarith

lemma blockIndex_mono (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T) :
    StrictMono (blockIndex a T) := by
  have hbt := blockTime_mono ha hsum hT
  intro i j hij
  by_contra hnot
  have hle : blockIndex a T j ≤ blockIndex a T i := by omega
  have hmono := (timeGrid_strictMono ha).monotone hle
  have hlt := hbt hij
  simp only [blockTime] at hlt hmono
  linarith

lemma blockTime_tendsto (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T) :
    Tendsto (fun j => blockTime a T j) atTop atTop := by
  have hbt := blockTime_mono ha hsum hT
  apply tendsto_atTop_atTop.mpr
  intro b
  obtain ⟨N, hN⟩ := exists_timeGrid_gt hsum b
  -- blockIndex j ≥ j (strictMono ℕ→ℕ), timeGrid (blockIndex j) ≥ timeGrid j... need blockTime j large:
  -- Use: blockTime (N) ≥ ? Instead: since blockTime j ≥ j*T? Prove by induction from succ_gt and blockTime 0 = 0.
  have hge : ∀ j : ℕ, (j : ℝ) * T ≤ blockTime a T j := by
    intro j
    induction j with
    | zero => simp [blockTime_zero]
    | succ k ih =>
      have hstep := blockTime_succ_gt ha hsum hT k
      have hk : ((k + 1 : ℕ) : ℝ) * T = (k : ℝ) * T + T := by push_cast; ring
      rw [hk]
      linarith
  obtain ⟨J, hJ⟩ := exists_nat_gt (b / T)
  refine ⟨J, fun j hj => ?_⟩
  have h1 : (J : ℝ) * T ≤ (j : ℝ) * T := by
    apply mul_le_mul_of_nonneg_right _ hT.le
    exact_mod_cast hj
  have h2 : b < (J : ℝ) * T := by
    rw [div_lt_iff₀ hT] at hJ
    linarith
  exact le_trans h2.le (le_trans h1 (hge j))

lemma exists_blockTime_le_lt (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T)
    (t : ℝ) (ht : 0 ≤ t) :
    blockTime a T (blockOfTime a T t) ≤ t ∧ t < blockTime a T (blockOfTime a T t + 1) := by
  have hfin : {j : ℕ | blockTime a T j ≤ t}.Finite := by
    obtain ⟨N, hN⟩ := exists_timeGrid_gt hsum t
    -- if j ≥ N then blockTime j ≥ timeGrid j ≥ timeGrid N > t since blockIndex j ≥ j
    apply Set.Finite.subset (Set.finite_le_nat N)
    intro j hj
    simp only [Set.mem_setOf_eq] at hj ⊢
    by_contra hgt
    have hle : N ≤ j := by omega
    have hbj : j ≤ blockIndex a T j := (blockIndex_mono ha hsum hT).le_apply
    have hmono1 : timeGrid a N ≤ timeGrid a (blockIndex a T j) :=
      (timeGrid_strictMono ha).monotone (le_trans hle hbj)
    unfold blockTime at hj
    linarith [hN, hj, hmono1]
  have hne : {j : ℕ | blockTime a T j ≤ t}.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [Set.mem_setOf_eq, blockTime_zero]
    exact ht
  have hmem : blockOfTime a T t ∈ {j : ℕ | blockTime a T j ≤ t} := hne.csSup_mem hfin
  have hle1 : blockTime a T (blockOfTime a T t) ≤ t := hmem
  refine ⟨hle1, ?_⟩
  by_contra hnot
  have hle2 : blockOfTime a T t + 1 ≤ blockOfTime a T t :=
    le_csSup hfin.bddAbove (le_of_not_gt hnot)
  omega

lemma blockOfIndex_spec (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T) (n : ℕ) :
    blockIndex a T (blockOfIndex a T n) ≤ n := by
  have hfin : {j : ℕ | blockIndex a T j ≤ n}.Finite := by
    apply Set.Finite.subset (Set.finite_le_nat n)
    intro j hj
    simp only [Set.mem_setOf_eq] at hj ⊢
    have hle : j ≤ blockIndex a T j := (blockIndex_mono ha hsum hT).le_apply
    omega
  have hne : {j : ℕ | blockIndex a T j ≤ n}.Nonempty := by
    refine ⟨0, ?_⟩
    simp [blockIndex]
  have hmem : blockOfIndex a T n ∈ {j : ℕ | blockIndex a T j ≤ n} := hne.csSup_mem hfin
  exact hmem

lemma blockIndex_succ_gt_blockOfIndex (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T) (n : ℕ) :
    n < blockIndex a T (blockOfIndex a T n + 1) := by
  set J := blockOfIndex a T n with hJ
  have hfin : {j : ℕ | blockIndex a T j ≤ n}.Finite := by
    apply Set.Finite.subset (Set.finite_le_nat n)
    intro j hj
    simp only [Set.mem_setOf_eq] at hj ⊢
    have hle : j ≤ blockIndex a T j := (blockIndex_mono ha hsum hT).le_apply
    omega
  have hne : {j : ℕ | blockIndex a T j ≤ n}.Nonempty := ⟨0, by simp [blockIndex]⟩
  by_contra hnot
  have hle : blockIndex a T (J + 1) ≤ n := by omega
  have hle2 : J + 1 ≤ J := le_csSup hfin.bddAbove hle
  omega

lemma blockTime_blockOfTime_succ (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T)
    (t : ℝ) (ht : 0 ≤ t) :
    blockTime a T (blockOfTime a T t) ≤ t ∧ t < blockTime a T (blockOfTime a T t + 1) :=
  exists_blockTime_le_lt ha hsum hT t ht

lemma lipScaledField {K : NNReal} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : LipschitzWith K h) (r : ℝ) (hr : 0 < r) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖scaledField h r x - scaledField h r y‖ ≤ (K : ℝ) * ‖x - y‖ := by
  have h1 : dist (h (r • x)) (h (r • y)) ≤ (K : ℝ) * dist (r • x) (r • y) := hf.dist_le_mul _ _
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at h1
  have h2 : ‖h (r • x) - h (r • y)‖ ≤ (K : ℝ) * ‖x - y‖ * r := by linarith [h1]
  have h3 : ‖h (r • x) - h (r • y)‖ * r⁻¹ ≤ (K : ℝ) * ‖x - y‖ * r * r⁻¹ :=
    mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hr.le)
  have h4 : (K : ℝ) * ‖x - y‖ * r * r⁻¹ = (K : ℝ) * ‖x - y‖ := by field_simp
  unfold scaledField
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, mul_comm]
  linarith [h3]

lemma lipScaledField0 {K : NNReal} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : LipschitzWith K h) (r : ℝ) (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    ‖scaledField h r x‖ ≤ ‖scaledField h r 0‖ + (K : ℝ) * ‖x‖ := by
  have h1 := lipScaledField hf r hr x 0
  simp only [sub_zero] at h1
  have h2 : ‖scaledField h r x‖ ≤ ‖scaledField h r x - scaledField h r 0‖ + ‖scaledField h r 0‖ := by
    have := norm_add_le (scaledField h r x - scaledField h r 0) (scaledField h r 0)
    simpa using this
  linarith [h1, h2]

lemma hInf_lip_norm_le {K : NNReal} {h hInf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : LipschitzWith K h)
    (hconv : ∀ x : EuclideanSpace ℝ (Fin d), Tendsto (fun r : ℝ => scaledField h r x) atTop (𝓝 (hInf x)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖hInf x - hInf y‖ ≤ (K : ℝ) * ‖x - y‖ := by
  have hle : ∀ r : ℝ, 0 < r → ‖scaledField h r x - scaledField h r y‖ ≤ (K : ℝ) * ‖x - y‖ :=
    fun r hr => lipScaledField hf r hr x y
  have htend : Tendsto (fun r : ℝ => ‖scaledField h r x - scaledField h r y‖) atTop
      (𝓝 ‖hInf x - hInf y‖) := by
    have hx := hconv x
    have hy := hconv y
    have hsub := hx.sub hy
    have hnormc := hsub.norm
    simpa using hnormc
  have hev : ∀ᶠ r : ℝ in atTop, ‖scaledField h r x - scaledField h r y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    exact eventually_atTop.mpr ⟨1, fun r hr => hle r (by linarith)⟩
  exact le_of_tendsto_of_tendsto htend tendsto_const_nhds hev

lemma hInf_norm_le {K : NNReal} {h hInf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : LipschitzWith K h)
    (hconv : ∀ x : EuclideanSpace ℝ (Fin d), Tendsto (fun r : ℝ => scaledField h r x) atTop (𝓝 (hInf x)))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖hInf x‖ ≤ ‖hInf 0‖ + (K : ℝ) * ‖x‖ := by
  have h1 := hInf_lip_norm_le hf hconv x 0
  simp only [sub_zero] at h1
  have h2 : ‖hInf x‖ ≤ ‖hInf x - hInf 0‖ + ‖hInf 0‖ := by
    have := norm_add_le (hInf x - hInf 0) (hInf 0)
    simpa using this
  linarith [h1, h2]

lemma scaledField0_norm_le {K : NNReal} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : LipschitzWith K h) (r : ℝ) (hr : 1 ≤ r) :
    ‖scaledField h r 0‖ ≤ ‖h 0‖ := by
  unfold scaledField
  simp only [smul_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (lt_of_lt_of_le zero_lt_one hr)]
  have hle : r⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    exact .inr hr
  have := mul_le_mul_of_nonneg_right hle (norm_nonneg (h 0))
  simpa using this

lemma hInf0_norm_le {K : NNReal} {h hInf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : LipschitzWith K h)
    (hconv : ∀ x : EuclideanSpace ℝ (Fin d), Tendsto (fun r : ℝ => scaledField h r x) atTop (𝓝 (hInf x))) :
    ‖hInf 0‖ ≤ ‖h 0‖ := by
  have hev : ∀ᶠ r : ℝ in atTop, ‖scaledField h r 0‖ ≤ ‖h 0‖ := by
    exact eventually_atTop.mpr ⟨1, fun r hr => scaledField0_norm_le hf r hr⟩
  have htend : Tendsto (fun r : ℝ => ‖scaledField h r 0‖) atTop (𝓝 ‖hInf 0‖) := by
    simpa using (hconv 0).norm
  exact le_of_tendsto_of_tendsto htend tendsto_const_nhds hev

lemma derivIci_of_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a b t : ℝ}
    (h : HasDerivWithinAt f f' (Set.Ico a b) t) (ht : t ∈ Set.Ico a b) :
    HasDerivWithinAt f f' (Set.Ici t) t := by
  apply h.mono_of_mem_nhdsWithin
  have hsub : Set.Ici t ∩ Set.Iio b ⊆ Set.Ico a b := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := hs
    simp only [Set.mem_Ici] at hs1
    simp only [Set.mem_Iio] at hs2
    exact ⟨le_trans ht.1 hs1, hs2⟩
  have hmem : Set.Ici t ∩ Set.Iio b ∈ 𝓝[Set.Ici t] t :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2)
  exact mem_of_superset hmem hsub

lemma continuousOn_Icc_lt_of_deriv_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : ℝ → E} {a b bX : ℝ} (hbX : bX < b)
    (hderiv : ∀ s ∈ Set.Ico a b, HasDerivWithinAt f (f' s) (Set.Ico a b) s) :
    ContinuousOn f (Set.Icc a bX) := by
  intro x hx
  have hxb : x < b := lt_of_le_of_lt hx.2 hbX
  have hxIco : x ∈ Set.Ico a b := ⟨hx.1, hxb⟩
  have hc : ContinuousWithinAt f (Set.Ico a b) x := (hderiv x hxIco).continuousWithinAt
  apply hc.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [Iio_mem_nhds hxb] with y hyb hyIcc
  exact ⟨hyIcc.1, hyb⟩

lemma gronwallBound_zero_le {δ K x : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hx : 0 ≤ x) :
    gronwallBound δ K 0 x ≤ δ * Real.exp (K * x) := by
  by_cases hK0 : K = 0
  · simp [hK0, gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK0]
    simp

/-- Per-block bound: if `y` solves `ẏ = F(y)` on `Ico A B` within `Ico A B`, with
`‖F z‖ ≤ K‖z‖ + M`, `‖y A‖ ≤ δ₀`, then for `t ∈ Icc A B` with `t < B` (interior),
`‖y t‖ ≤ δ₀ * exp (K*(t-A)) + (M/K)*(exp(K*(t-A))-1)` schematically via gronwallBound;
we conclude the cruder `‖y t‖ ≤ (δ₀ + M*(B-A)) * exp (K*(B-A))` when `K*(B-A)` bounded.
Here we prove the direct gronwallBound estimate on `Icc A (B)` extended: apply on
`Icc A t'` for any `t' < B`, `t ≤ t'`. The caller chooses `t' = (t+B)/2` etc.
We instead prove pointwise for `t ∈ Ico A B` by applying Gronwall on `Icc A s`
with `s` strictly between `t` and `B` — in fact take `s = t` when `t < B` is false at right end;
so take any `s` with `t ≤ s < B` (exists iff `t < B`). -/
lemma flow_norm_le_on_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {y : ℝ → E} {A B K M δ₀ : ℝ} (hAB : A < B)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hδ₀ : 0 ≤ δ₀)
    (hy : ∀ t ∈ Set.Ico A B, HasDerivWithinAt y (F (y t)) (Set.Ico A B) t)
    (hF : ∀ z : E, ‖F z‖ ≤ K * ‖z‖ + M)
    (hinit : ‖y A‖ ≤ δ₀)
    {t : ℝ} (ht : t ∈ Set.Ico A B) :
    ‖y t‖ ≤ gronwallBound δ₀ K M (t - A) := by
  -- choose s with t ≤ s < B, s ≥ A; take s = (t + B)/2 if t < B... ht.2 : t < B, so s := (t+B)/2 works and t ∈ Icc A s
  set s := (t + B) / 2 with hs_def
  have hts : t ≤ s := by rw [hs_def]; linarith [ht.2]
  have hsB : s < B := by rw [hs_def]; linarith [ht.2]
  have hAs : A ≤ s := le_trans ht.1 hts
  have hcont : ContinuousOn y (Set.Icc A s) :=
    continuousOn_Icc_lt_of_deriv_Ico (f' := fun u => F (y u)) hsB (fun u hu => hy u hu)
  have hderivIci : ∀ u ∈ Set.Ico A s, HasDerivWithinAt y (F (y u)) (Set.Ici u) u := by
    intro u hu
    have huB : u ∈ Set.Ico A B := ⟨hu.1, lt_of_lt_of_le hu.2 hsB.le⟩
    exact derivIci_of_Ico (hy u huB) huB
  have hbound : ∀ u ∈ Set.Ico A s, ‖F (y u)‖ ≤ K * ‖y u‖ + M := fun u _ => hF (y u)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderivIci hinit hbound t ⟨ht.1, hts⟩
  -- h : ‖y t‖ ≤ gronwallBound δ₀ K M (t - A)  (since a = A)
  exact h


lemma flow_bound_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {y : ℝ → E} {A B K M δ₀ L C : ℝ} (hAB : A < B)
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hy : ∀ t ∈ Set.Ico A B, HasDerivWithinAt y (F (y t)) (Set.Ico A B) t)
    (hF : ∀ z : E, ‖F z‖ ≤ K * ‖z‖ + M)
    (hinit : ‖y A‖ ≤ δ₀) (hδ₀ : 0 ≤ δ₀)
    (hL : B - A ≤ L) (hL0 : 0 ≤ L)
    (hC : gronwallBound δ₀ K M L ≤ C)
    {t : ℝ} (ht : t ∈ Set.Ico A B) :
    ‖y t‖ ≤ C := by
  have h1 := flow_norm_le_on_Ico hAB hK hM hδ₀ hy hF hinit ht
  have hmono : gronwallBound δ₀ K M (t - A) ≤ gronwallBound δ₀ K M L := by
    apply gronwallBound_mono hδ₀ hM hK
    linarith [ht.1, ht.2, hL]
  exact le_trans h1 (le_trans hmono hC)

lemma gronwallBound_le_const {δ₀ K M L : ℝ} (hδ₀ : 0 ≤ δ₀) (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    gronwallBound δ₀ K M L ≤ (δ₀ + M * L) * Real.exp (K * L) := by
  by_cases hK0 : K = 0
  · have hexp : (1:ℝ) ≤ Real.exp (K * L) := by
      have : (0:ℝ) ≤ K * L := mul_nonneg hK hL
      have h := Real.add_one_le_exp (K * L)
      linarith [this]
    have h2 : δ₀ + M * L ≤ (δ₀ + M * L) * Real.exp (K * L) := by
      have hnn : (0:ℝ) ≤ δ₀ + M * L := by positivity
      calc δ₀ + M * L = (δ₀ + M * L) * 1 := by ring
        _ ≤ (δ₀ + M * L) * Real.exp (K * L) := mul_le_mul_of_nonneg_left hexp hnn
    have hgoal : gronwallBound δ₀ K M L = δ₀ + M * L := by simp [hK0, gronwallBound_K0]
    rw [hgoal]; exact h2
  · rw [gronwallBound_of_K_ne_0 hK0]
    simp only []
    have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hexp1 : (1:ℝ) ≤ Real.exp (K * L) := by
      have hnn : (0:ℝ) ≤ K * L := mul_nonneg hK hL
      have h := Real.add_one_le_exp (K * L)
      linarith [hnn]
    have hexp0 : (0:ℝ) ≤ Real.exp (K * L) := (Real.exp_pos _).le
    have hML : M / K * (Real.exp (K * L) - 1) ≤ M * L * Real.exp (K * L) := by
      have hsub : Real.exp (K * L) - 1 ≤ K * L * Real.exp (K * L) := by
        have hpos : (0:ℝ) < Real.exp (K * L) := Real.exp_pos _
        have hneg : (1:ℝ) - (K * L) ≤ Real.exp (-(K * L)) := by
          have h := Real.add_one_le_exp (-(K * L))
          linarith
        have h1 : (1:ℝ) - Real.exp (-(K * L)) ≤ K * L := by linarith [hneg]
        have h2 : Real.exp (K * L) * (1 - Real.exp (-(K * L))) ≤ Real.exp (K * L) * (K * L) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
        have h3 : Real.exp (K * L) * (1 - Real.exp (-(K * L))) = Real.exp (K * L) - 1 := by
          rw [mul_sub, mul_one, ← Real.exp_add]
          simp
        linarith [h2, h3.le]
      have hdiv : M / K * (Real.exp (K * L) - 1) ≤ M / K * (K * L * Real.exp (K * L)) := by
        apply mul_le_mul_of_nonneg_left hsub (by positivity)
      have heq : M / K * (K * L * Real.exp (K * L)) = M * L * Real.exp (K * L) := by
        field_simp
      linarith [hdiv, heq.le]
    calc δ₀ * Real.exp (K * L) + M / K * (Real.exp (K * L) - 1)
        ≤ δ₀ * Real.exp (K * L) + M * L * Real.exp (K * L) := by linarith [hML]
      _ = (δ₀ + M * L) * Real.exp (K * L) := by ring


lemma blockOfTime_blockTime (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T) (j : ℕ) :
    blockOfTime a T (blockTime a T j) = j := by
  have hbt := blockTime_mono ha hsum hT
  have hfin : {k : ℕ | blockTime a T k ≤ blockTime a T j}.Finite := by
    apply Set.Finite.subset (Set.finite_le_nat j)
    intro k hk
    simp only [Set.mem_setOf_eq] at hk ⊢
    by_contra hgt
    have hlt : j < k := by omega
    have h1 := hbt hlt
    linarith [hk, h1.le]
  have hne : {k : ℕ | blockTime a T k ≤ blockTime a T j}.Nonempty := ⟨j, Set.mem_setOf_eq.mpr le_rfl⟩
  have hmem : blockOfTime a T (blockTime a T j) ∈ {k : ℕ | blockTime a T k ≤ blockTime a T j} :=
    hne.csSup_mem hfin
  have hle1 : blockTime a T (blockOfTime a T (blockTime a T j)) ≤ blockTime a T j := hmem
  have hle2 : j ≤ blockOfTime a T (blockTime a T j) := le_csSup hfin.bddAbove (Set.mem_setOf_eq.mpr le_rfl)
  by_contra hne2
  rcases lt_or_gt_of_ne hne2 with hlt | hgt
  · have := hbt hlt
    linarith [this, hle1]
  · have := hbt hgt
    -- j < blockOfTime gives blockTime j < blockTime (blockOfTime), contradicting hle1? No: hle1 is ≤, this gives <, contradiction via linarith with hle1
    linarith [this, hle1]

lemma phiBlock_at_blockTime_succ (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (j : ℕ) :
    phiBlock a T x j (blockTime a T j) = (blockScale a T x j)⁻¹ • x (blockIndex a T j) := by
  unfold phiBlock
  have h1 : blockTime a T j = timeGrid a (blockIndex a T j) := rfl
  rw [h1]
  exact gridInterp_at_grid ha hsum (blockIndex a T j)

lemma phi_norm_le_one_at_blockTime (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (j : ℕ) :
    ‖phi a T x (blockTime a T j)‖ ≤ 1 := by
  have h1 : phi a T x (blockTime a T j) = (blockScale a T x j)⁻¹ • x (blockIndex a T j) := by
    have h2 : phi a T x (blockTime a T j) = phiBlock a T x j (blockTime a T j) := by
      unfold phi
      rw [blockOfTime_blockTime ha hsum hT j]
    rw [h2]
    exact phiBlock_at_blockTime_succ ha hsum hT j
  rw [h1]
  have hr : (0:ℝ) < blockScale a T x j := by
    unfold blockScale
    have : (0:ℝ) ≤ ‖x (blockIndex a T j)‖ := norm_nonneg _
    have hmax : (1:ℝ) ≤ max 1 ‖x (blockIndex a T j)‖ := le_max_left _ _
    linarith
  have hscale : ‖x (blockIndex a T j)‖ ≤ blockScale a T x j := by
    unfold blockScale
    exact le_max_right _ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  have h3 : (blockScale a T x j)⁻¹ * ‖x (blockIndex a T j)‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ hr]
    simpa using hscale
  exact h3


lemma phi_norm_le_of_blockTime (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (j : ℕ) :
    ‖phi a T x (blockTime a T j)‖ ≤ 1 := phi_norm_le_one_at_blockTime ha hsum hT j

/-- Scaled-flow bound on each block interior, with explicit constant. -/
lemma scaled_flow_block_bound {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : NNReal} (hf : LipschitzWith K h) (hKnn : (0:ℝ) ≤ (K:ℝ))
    (ha : ∀ n, 0 < a n) (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T)
    (ha1 : ∀ n, a n ≤ 1)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {φh : ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow : IsScaledFlowOnBlocks h a T x φh) (j : ℕ)
    {t : ℝ} (ht : t ∈ Set.Ico (blockTime a T j) (blockTime a T (j + 1))) :
    ‖φh t‖ ≤ (1 + ‖h 0‖ * (T + 1)) * Real.exp ((K:ℝ) * (T + 1)) := by
  have hAB : blockTime a T j < blockTime a T (j + 1) := by
    have := blockTime_succ_gt ha hsum hT j
    linarith
  have hinit_eq : φh (blockTime a T j) = phi a T x (blockTime a T j) := (hflow j).1
  have hinit_norm : ‖φh (blockTime a T j)‖ ≤ 1 := by
    rw [hinit_eq]
    exact phi_norm_le_one_at_blockTime ha hsum hT j
  have hderiv : ∀ u ∈ Set.Ico (blockTime a T j) (blockTime a T (j + 1)),
      HasDerivWithinAt φh (scaledField h (blockScale a T x j) (φh u))
        (Set.Ico (blockTime a T j) (blockTime a T (j + 1))) u := (hflow j).2
  have hrpos : (0:ℝ) < blockScale a T x j := by
    unfold blockScale
    have h1 : (1:ℝ) ≤ max 1 ‖x (blockIndex a T j)‖ := le_max_left _ _
    linarith [norm_nonneg (x (blockIndex a T j))]
  have hF : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖scaledField h (blockScale a T x j) z‖ ≤ (K:ℝ) * ‖z‖ + ‖h 0‖ := by
    intro z
    have h1 := lipScaledField0 hf (blockScale a T x j) hrpos z
    have h2 := scaledField0_norm_le hf (blockScale a T x j) (by
      unfold blockScale
      exact le_max_left _ _)
    linarith [h1, h2]
  have hLle : blockTime a T (j + 1) - blockTime a T j ≤ T + 1 := by
    have h := blockTime_succ_le ha hsum hT ha1 j
    linarith
  have hCbound := gronwallBound_le_const (δ₀ := (1:ℝ)) (K := (K:ℝ)) (M := ‖h 0‖) (L := T + 1)
    zero_le_one hKnn (norm_nonneg _) (by linarith [hT])
  have hbound := flow_bound_uniform (F := scaledField h (blockScale a T x j)) (y := φh)
    (A := blockTime a T j) (B := blockTime a T (j + 1)) (K := (K:ℝ)) (M := ‖h 0‖) (δ₀ := 1) (L := T + 1)
    (C := (1 + ‖h 0‖ * (T + 1)) * Real.exp ((K:ℝ) * (T + 1)))
    hAB hKnn (norm_nonneg _) hderiv hF hinit_norm zero_le_one hLle (by linarith [hT]) hCbound ht
  exact hbound

lemma fluid_flow_block_bound {h hInf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : NNReal} (hf : LipschitzWith K h)
    (hconv : ∀ x : EuclideanSpace ℝ (Fin d), Tendsto (fun r : ℝ => scaledField h r x) atTop (𝓝 (hInf x)))
    (hKnn : (0:ℝ) ≤ (K:ℝ))
    (ha : ∀ n, 0 < a n) (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T)
    (ha1 : ∀ n, a n ≤ 1)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {φi : ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow : IsFluidFlowOnBlocks hInf a T x φi) (j : ℕ)
    {t : ℝ} (ht : t ∈ Set.Ico (blockTime a T j) (blockTime a T (j + 1))) :
    ‖φi t‖ ≤ (1 + ‖h 0‖ * (T + 1)) * Real.exp ((K:ℝ) * (T + 1)) := by
  have hAB : blockTime a T j < blockTime a T (j + 1) := by
    have := blockTime_succ_gt ha hsum hT j
    linarith
  have hinit_eq : φi (blockTime a T j) = phi a T x (blockTime a T j) := (hflow j).1
  have hinit_norm : ‖φi (blockTime a T j)‖ ≤ 1 := by
    rw [hinit_eq]
    exact phi_norm_le_one_at_blockTime ha hsum hT j
  have hderiv : ∀ u ∈ Set.Ico (blockTime a T j) (blockTime a T (j + 1)),
      HasDerivWithinAt φi (hInf (φi u))
        (Set.Ico (blockTime a T j) (blockTime a T (j + 1))) u := (hflow j).2
  have hF : ∀ z : EuclideanSpace ℝ (Fin d), ‖hInf z‖ ≤ (K:ℝ) * ‖z‖ + ‖h 0‖ := by
    intro z
    have h1 := hInf_norm_le hf hconv z
    have h2 := hInf0_norm_le hf hconv
    linarith [h1, h2]
  have hLle : blockTime a T (j + 1) - blockTime a T j ≤ T + 1 := by
    have h := blockTime_succ_le ha hsum hT ha1 j
    linarith
  have hCbound := gronwallBound_le_const (δ₀ := (1:ℝ)) (K := (K:ℝ)) (M := ‖h 0‖) (L := T + 1)
    zero_le_one hKnn (norm_nonneg _) (by linarith [hT])
  have hbound := flow_bound_uniform (F := hInf) (y := φi)
    (A := blockTime a T j) (B := blockTime a T (j + 1)) (K := (K:ℝ)) (M := ‖h 0‖) (δ₀ := 1) (L := T + 1)
    (C := (1 + ‖h 0‖ * (T + 1)) * Real.exp ((K:ℝ) * (T + 1)))
    hAB hKnn (norm_nonneg _) hderiv hF hinit_norm zero_le_one hLle (by linarith [hT]) hCbound ht
  exact hbound


lemma scaled_flow_at_blockTime {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : ∀ n, 0 < a n) (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {φh : ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow : IsScaledFlowOnBlocks h a T x φh) (j : ℕ) :
    ‖φh (blockTime a T j)‖ ≤ 1 := by
  rw [(hflow j).1]
  exact phi_norm_le_one_at_blockTime ha hsum hT j

lemma fluid_flow_at_blockTime {hInf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : ∀ n, 0 < a n) (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {φi : ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow : IsFluidFlowOnBlocks hInf a T x φi) (j : ℕ) :
    ‖φi (blockTime a T j)‖ ≤ 1 := by
  rw [(hflow j).1]
  exact phi_norm_le_one_at_blockTime ha hsum hT j

lemma exists_block_of_time (ha : ∀ n, 0 < a n)
    (hsum : Tendsto (fun n => timeGrid a n) atTop atTop) (hT : 0 < T)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ j : ℕ, t ∈ Set.Ico (blockTime a T j) (blockTime a T (j + 1)) := by
  obtain ⟨hlo, hhi⟩ := exists_blockTime_le_lt ha hsum hT t ht
  exact ⟨blockOfTime a T t, hlo, hhi⟩

end Aux2864

theorem solution {d : ℕ}
    (h hInf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hA1 : AssumptionA1 h hInf) (T : ℝ) (hT : 0 < T) (a : ℕ → ℝ)
    (ha : TaperingStepsize a ∨ BoundedStepsize a) :
    ∃ Cbar : ℝ,
      (∀ (x : ℕ → EuclideanSpace ℝ (Fin d)) (φh : ℝ → EuclideanSpace ℝ (Fin d)),
        IsScaledFlowOnBlocks h a T x φh → ∀ t : ℝ, 0 ≤ t → ‖φh t‖ ≤ Cbar) ∧
      (∀ (x : ℕ → EuclideanSpace ℝ (Fin d)) (φi : ℝ → EuclideanSpace ℝ (Fin d)),
        IsFluidFlowOnBlocks hInf a T x φi → ∀ t : ℝ, 0 ≤ t → ‖φi t‖ ≤ Cbar) := by
  obtain ⟨K, hf⟩ := hA1.1
  obtain ⟨hconv, -⟩ := hA1.2
  have hKnn : (0:ℝ) ≤ (K:ℝ) := K.coe_nonneg
  obtain ⟨hapos, hsum⟩ := stepsize_pos_and_tendsto ha
  have ha1 : ∀ n, a n ≤ 1 := stepsize_le_one ha
  -- Cbar must dominate both the interior Gronwall bound and 1 (endpoint values)
  refine ⟨max 1 ((1 + ‖h 0‖ * (T + 1)) * Real.exp ((K:ℝ) * (T + 1))), ?_, ?_⟩
  · intro x φh hflow t ht
    obtain ⟨j, hjt⟩ := exists_block_of_time hapos hsum hT t ht
    -- t ∈ Ico (blockTime j) (blockTime (j+1)): two cases: t = blockTime j or interior.
    -- Interior case: use block bound. Endpoint case: use next-block initial condition bound (≤1).
    -- Note block bound lemma applies to all t ∈ Ico including left endpoint (Gronwall at A gives ‖y A‖ ≤ δ₀ ≤ C since C ≥ ...). Our gronwallBound δ₀ K M 0 = δ₀, and mono to L gives ≤ C. So block bound covers endpoint too! Check: flow_norm_le_on_Ico at t=A: s=(A+B)/2, t∈Icc A s, bound gronwallBound δ₀ K M 0 ≤ gronwallBound ... L ≤ C. Yes.
    have hbound := scaled_flow_block_bound hf hKnn hapos hsum hT ha1 hflow j hjt
    exact le_trans hbound (le_max_right _ _)
  · intro x φi hflow t ht
    obtain ⟨j, hjt⟩ := exists_block_of_time hapos hsum hT t ht
    have hbound := fluid_flow_block_bound hf hconv hKnn hapos hsum hT ha1 hflow j hjt
    exact le_trans hbound (le_max_right _ _)

