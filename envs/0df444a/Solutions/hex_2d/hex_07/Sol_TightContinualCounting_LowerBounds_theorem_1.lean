-- Prove2me | solution 1 for TightContinualCounting.LowerBounds.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:52:56.811494+00:00
-- url     : https://prove2.me/submissions/df65b332-566f-4030-bfe0-685ce881595f

import Mathlib
import Definitions.hex_e2.hex_8e.Def_ContinualCounting_IsDP
import Definitions.hex_4a.hex_c0.Def_TightContinualCounting_LowerBounds_errors
import Definitions.hex_94.hex_f9.Def_TightContinualCounting_LowerBounds_parameters
import Theorems.hex_8e.hex_25.Thm_TightContinualCounting_LowerBounds_lemma_11
import Theorems.hex_37.hex_54.Thm_TightContinualCounting_LowerBounds_lemma_12

open MeasureTheory
open scoped ENNReal
open TightContinualCounting.LowerBounds

lemma tc_meas_probe {d : ℕ} (φ : ProbeRule) (u : Finset (Fin d)) :
    Measurable fun y : Fin d → ℝ => probe φ u y := by
  cases φ with
  | mid =>
    simp only [probe, midProbe, coordinateMax, coordinateMin]
    by_cases h : u.Nonempty
    · simp only [h, dif_pos]
      have h1 : (fun y : Fin d → ℝ => u.sup' h y) = u.sup' h (fun i y => y i) := by
        funext y; rw [Finset.sup'_apply]
      have h2 : (fun y : Fin d → ℝ => u.inf' h y) = u.inf' h (fun i y => y i) := by
        funext y; rw [Finset.inf'_apply]
      have m1 : Measurable fun y : Fin d → ℝ => u.sup' h y := by
        rw [h1]; exact Finset.measurable_sup' h fun i _ => measurable_pi_apply i
      have m2 : Measurable fun y : Fin d → ℝ => u.inf' h y := by
        rw [h2]
        exact Finset.inf'_induction h _ (fun _ hf _ hg => hf.inf hg) fun i _ => measurable_pi_apply i
      fun_prop
    · simp only [h, dif_neg, not_false_eq_true]
      fun_prop
  | mean =>
    simp only [probe, meanProbe]
    fun_prop

lemma tc_meas_score (H k : ℕ) (a : ℝ) (φ : ProbeRule) (j : Fin (4 ^ H)) :
    Measurable fun y : Fin (k * 4 ^ H) → ℝ => score H k a φ j y := by
  have hp := fun u : Finset (Fin (k * 4 ^ H)) => tc_meas_probe φ u
  have hw : ∀ τ h v i, Measurable fun y : Fin (k * 4 ^ H) → ℝ => scoreWeight H k a φ τ y h v i := by
    intro τ h v i
    unfold scoreWeight clip
    split_ifs <;> fun_prop
  unfold score pathSum
  fun_prop

/-- Averaging a pointwise lower bound on the leaf fraction gives a lower bound on tagging. -/
lemma tc_tag {n : ℕ} (H k : ℕ) (hq : k * 4 ^ H ≤ n)
    (M : (Fin n → Bool) → Measure (Fin n → ℝ)) (hM : ∀ x, IsProbabilityMeasure (M x))
    (a : ℝ) (φ : ProbeRule) (A : ℝ≥0∞)
    (G : (Fin (4 ^ H) → Bool) → (Fin n → ℝ) → ℝ≥0∞) (hG : ∀ x, Measurable (G x))
    (B : ℝ≥0∞) (hB : ∀ x, ∫⁻ W, G x W ∂M (expand n k x) ≤ B)
    (h : ∀ x W, A ≤ uniformFinite (Fin (4 ^ H))
        {j | (H : ℝ) / 4 ≤ score H k a φ j (shiftedResidual H k hq x W j)} + G x W) :
    A ≤ taggingProbability H k hq M a φ + B := by
  classical
  set S : (Fin (4 ^ H) → Bool) → Fin (4 ^ H) → Set (Fin n → ℝ) := fun x j =>
    {W | (H : ℝ) / 4 ≤ score H k a φ j (shiftedResidual H k hq x W j)} with hSdef
  have hS : ∀ x j, MeasurableSet (S x j) := by
    intro x j
    refine measurableSet_le measurable_const ((tc_meas_score H k a φ j).comp ?_)
    unfold shiftedResidual
    fun_prop
  set m := ((4 ^ H : ℕ) : ℝ≥0∞) with hm
  have hm0 : m ≠ 0 := by simp [m]
  have hmt : m ≠ ⊤ := by simp [m]
  have hu : ∀ x W, m * uniformFinite (Fin (4 ^ H))
      {j | (H : ℝ) / 4 ≤ score H k a φ j (shiftedResidual H k hq x W j)} =
      ∑ j, (S x j).indicator 1 W := by
    intro x W
    have hset : {j | (H : ℝ) / 4 ≤ score H k a φ j (shiftedResidual H k hq x W j)} =
        ((Finset.univ.filter fun j => W ∈ S x j : Finset (Fin (4 ^ H))) : Set (Fin (4 ^ H))) := by
      ext; simp [hSdef]
    rw [hset, uniformFinite, Measure.smul_apply, Measure.count_apply_finset, Fintype.card_fin,
      smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simpa [m] using hm0)
        (by simpa [m] using hmt), one_mul]
    simp only [Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
  have hx : ∀ x, m * A ≤ ∑ j, M (expand n k x) (S x j) + m * B := by
    intro x
    simp only [← lintegral_indicator_one (hS _ _)]
    rw [← lintegral_finsetSum _ fun j _ => measurable_one.indicator (hS _ _)]
    calc m * A = ∫⁻ _, m * A ∂M (expand n k x) := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ W, ((∑ j, (S x j).indicator 1 W) + m * G x W) ∂M (expand n k x) := by
          refine lintegral_mono fun W => ?_
          rw [← hu, ← mul_add]
          gcongr; exact h x W
      _ = (∫⁻ W, ∑ j, (S x j).indicator 1 W ∂M (expand n k x)) +
            m * ∫⁻ W, G x W ∂M (expand n k x) := by
          rw [lintegral_add_right _ ((hG x).const_mul _), lintegral_const_mul _ (hG x)]
      _ ≤ _ := by gcongr; exact hB x
  unfold taggingProbability
  set N := (Fintype.card (Fin (4 ^ H) → Bool) : ℝ≥0∞)
  have hNm : N * m ≠ 0 := by simp [N, m]
  have hNm' : N * m ≠ ⊤ := by simp [N, m, ENNReal.mul_eq_top]
  have hsum : (N * m) * A ≤ (∑ x, ∑ j, M (expand n k x) (S x j)) + (N * m) * B := by
    calc (N * m) * A = ∑ _x : Fin (4 ^ H) → Bool, m * A := by
          simp [Finset.sum_const, Finset.card_univ, N, mul_assoc]
      _ ≤ ∑ x : Fin (4 ^ H) → Bool, (∑ j, M (expand n k x) (S x j) + m * B) :=
          Finset.sum_le_sum fun x _ => hx x
      _ = _ := by
          rw [Finset.sum_add_distrib]
          simp [Finset.sum_const, Finset.card_univ, N, mul_assoc]
  calc A = (N * m)⁻¹ * ((N * m) * A) := (ENNReal.inv_mul_cancel_left hNm hNm').symm
    _ ≤ (N * m)⁻¹ * ((∑ x, ∑ j, M (expand n k x) (S x j)) + (N * m) * B) := by gcongr
    _ = _ := by rw [mul_add, ENNReal.inv_mul_cancel_left hNm hNm']

lemma tc_key_linf (n H k : ℕ) (hn : 1 ≤ n) (hH : 1 ≤ H) (hk : 1 ≤ k)
    (hq : k * 4 ^ H ≤ n)
    (M : (Fin n → Bool) → Measure (Fin n → ℝ)) (hM : ∀ x, IsProbabilityMeasure (M x))
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hDP : ContinualCounting.IsDP M ε δ)
    (a : ℝ) (ha : 1 < a) :
    ENNReal.ofReal (1 - 4 * a / Real.sqrt H) ≤
      ENNReal.ofReal (2 * Real.exp ((k : ℝ) * ε - (H : ℝ) / (32 * a ^ 2)) + groupDelta ε δ k) +
        ENNReal.ofReal (4 / ((k : ℝ) * H * (a - 1))) * ContinualCounting.linfError M := by
  set β := 4 / ((k : ℝ) * H * (a - 1)) with hβ
  have hβ0 : 0 ≤ β := by
    have : (0 : ℝ) < (k : ℝ) * H * (a - 1) := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      have : 0 < a - 1 := by linarith
      positivity
    positivity
  have key := tc_tag H k hq M hM a .mid (ENNReal.ofReal (1 - 4 * a / Real.sqrt H))
    (fun x W => ENNReal.ofReal β *
      ‖W - ContinualCounting.prefixSum (ContinualCounting.bitVec (expand n k x))‖ₑ)
    (fun x => by fun_prop) (ENNReal.ofReal β * ContinualCounting.linfError M)
    (fun x => by
      rw [lintegral_const_mul _ (by fun_prop)]
      gcongr
      exact le_iSup (fun x' => ∫⁻ y, ‖y - ContinualCounting.prefixSum
        (ContinualCounting.bitVec x')‖ₑ ∂(M x')) (expand n k x))
    (fun x W => by
      have h11 := (lemma_11 n H k hn hH hk hq a ha x W).1
      set R := residualMax k x W with hR
      have hR0 : 0 ≤ R := norm_nonneg _
      have e1 : 4 * R / ((k : ℝ) * H * (a - 1)) = β * R := by rw [hβ]; ring
      rw [e1] at h11
      calc ENNReal.ofReal (1 - 4 * a / Real.sqrt H)
          = ENNReal.ofReal ((1 - 4 * a / Real.sqrt H - β * R) + β * R) := by ring_nf
        _ ≤ ENNReal.ofReal (1 - 4 * a / Real.sqrt H - β * R) + ENNReal.ofReal (β * R) :=
            ENNReal.ofReal_add_le
        _ ≤ _ := by
            gcongr
            rw [ENNReal.ofReal_mul hβ0, hR, residualMax, ofReal_norm_eq_enorm])
  calc _ ≤ _ := key
    _ ≤ _ := by
      gcongr
      exact lemma_12 n H k hn hH hk hq M hM ε δ hε hδ hDP a ha .mid

lemma tc_restrict_sum {n q : ℕ} (hq : q ≤ n) (f : Fin n → ℝ) (hf : ∀ t, 0 ≤ f t) :
    ∑ t : Fin q, f (Fin.castLE hq t) ≤ ∑ t : Fin n, f t := by
  change ∑ t : Fin q, f (Fin.castLEEmb hq t) ≤ _
  rw [← Finset.sum_map Finset.univ (Fin.castLEEmb hq) f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => hf t

lemma tc_key_mean (n H k : ℕ) (hn : 1 ≤ n) (hH : 1 ≤ H) (hk : 1 ≤ k)
    (hq : k * 4 ^ H ≤ n) (hq4 : n ≤ 4 * (k * 4 ^ H))
    (M : (Fin n → Bool) → Measure (Fin n → ℝ)) (hM : ∀ x, IsProbabilityMeasure (M x))
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hDP : ContinualCounting.IsDP M ε δ)
    (a : ℝ) (ha : 1 < a) :
    ENNReal.ofReal (1 - 4 * a / Real.sqrt H) ≤
      ENNReal.ofReal (2 * Real.exp ((k : ℝ) * ε - (H : ℝ) / (32 * a ^ 2)) + groupDelta ε δ k) +
        ENNReal.ofReal (8 / ((k : ℝ) ^ 2 * H * (a - 1) ^ 2)) * (4 * meanSE M) := by
  set γ := 8 / ((k : ℝ) ^ 2 * H * (a - 1) ^ 2) with hγ
  have hγ0 : 0 ≤ γ := by
    have : (0 : ℝ) < (k : ℝ) ^ 2 * H * (a - 1) ^ 2 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      have : 0 < a - 1 := by linarith
      positivity
    positivity
  have hQ : ∀ x W, ENNReal.ofReal (residualMeanSquare H k hq x W) ≤
      4 * ENNReal.ofReal ((∑ t : Fin n, (W t - ContinualCounting.prefixSum
        (ContinualCounting.bitVec (expand n k x)) t) ^ 2) / (n : ℝ)) := by
    intro x W
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    unfold residualMeanSquare
    set f : Fin n → ℝ := fun t => (W t - ContinualCounting.prefixSum
        (ContinualCounting.bitVec (expand n k x)) t) ^ 2 with hf
    have hs := tc_restrict_sum hq f (fun t => sq_nonneg _)
    have hS0 : 0 ≤ ∑ t : Fin n, f t := Finset.sum_nonneg fun t _ => sq_nonneg _
    have hqpos : (0 : ℝ) < ((k * 4 ^ H : ℕ) : ℝ) := by
      have : 0 < k * 4 ^ H := Nat.mul_pos (by omega) (by positivity)
      exact_mod_cast this
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hq4' : (n : ℝ) ≤ 4 * ((k * 4 ^ H : ℕ) : ℝ) := by exact_mod_cast hq4
    show (∑ t : Fin (k * 4 ^ H), f (Fin.castLE hq t)) / _ ≤ 4 * ((∑ t, f t) / n)
    rw [div_le_iff₀ hqpos]
    calc _ ≤ ∑ t, f t := hs
      _ = 4 * ((∑ t, f t) / n) * ((n : ℝ) / 4) := by field_simp
      _ ≤ _ := by gcongr; linarith
  have key := tc_tag H k hq M hM a .mean (ENNReal.ofReal (1 - 4 * a / Real.sqrt H))
    (fun x W => ENNReal.ofReal γ * ENNReal.ofReal (residualMeanSquare H k hq x W))
    (fun x => by unfold residualMeanSquare; fun_prop) (ENNReal.ofReal γ * (4 * meanSE M))
    (fun x => by
      rw [lintegral_const_mul _ (by unfold residualMeanSquare; fun_prop)]
      gcongr
      calc _ ≤ ∫⁻ W, 4 * ENNReal.ofReal ((∑ t : Fin n, (W t - ContinualCounting.prefixSum
            (ContinualCounting.bitVec (expand n k x)) t) ^ 2) / (n : ℝ)) ∂M (expand n k x) :=
            lintegral_mono fun W => hQ x W
        _ ≤ _ := by
          rw [lintegral_const_mul' _ _ (by norm_num)]
          gcongr
          exact le_iSup (fun x' => ∫⁻ y, ENNReal.ofReal
            ((∑ t : Fin n, (y t - ContinualCounting.prefixSum
              (ContinualCounting.bitVec x') t) ^ 2) / (n : ℝ)) ∂(M x')) (expand n k x))
    (fun x W => by
      have h11 := (lemma_11 n H k hn hH hk hq a ha x W).2
      set R := residualMeanSquare H k hq x W with hR
      have e1 : 8 * R / ((k : ℝ) ^ 2 * H * (a - 1) ^ 2) = γ * R := by rw [hγ]; ring
      rw [e1] at h11
      calc ENNReal.ofReal (1 - 4 * a / Real.sqrt H)
          = ENNReal.ofReal ((1 - 4 * a / Real.sqrt H - γ * R) + γ * R) := by ring_nf
        _ ≤ ENNReal.ofReal (1 - 4 * a / Real.sqrt H - γ * R) + ENNReal.ofReal (γ * R) :=
            ENNReal.ofReal_add_le
        _ ≤ _ := by
            gcongr
            rw [ENNReal.ofReal_mul hγ0])
  calc _ ≤ _ := key
    _ ≤ _ := by
      gcongr
      exact lemma_12 n H k hn hH hk hq M hM ε δ hε hδ hDP a ha .mean

lemma tc_mean_le_max {n : ℕ} (hn : 1 ≤ n)
    (M : (Fin n → Bool) → Measure (Fin n → ℝ)) : meanSE M ≤ maxSE M := by
  unfold meanSE
  refine iSup_le fun x => ?_
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt : ∀ y : Fin n → ℝ, ENNReal.ofReal
      ((∑ t : Fin n, (y t - ContinualCounting.prefixSum (ContinualCounting.bitVec x) t) ^ 2)
        / (n : ℝ)) = (n : ℝ≥0∞)⁻¹ * ∑ t : Fin n, ENNReal.ofReal
          ((y t - ContinualCounting.prefixSum (ContinualCounting.bitVec x) t) ^ 2) := by
    intro y
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun t _ => sq_nonneg _), ENNReal.ofReal_inv_of_pos hnpos,
      ENNReal.ofReal_natCast]
  simp only [hpt]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ (fun t _ => by fun_prop)]
  have hle : ∀ t : Fin n, ∫⁻ y, ENNReal.ofReal
      ((y t - ContinualCounting.prefixSum (ContinualCounting.bitVec x) t) ^ 2) ∂(M x) ≤ maxSE M :=
    fun t => le_trans (le_iSup (fun t : Fin n => ∫⁻ y, ENNReal.ofReal
      ((y t - ContinualCounting.prefixSum (ContinualCounting.bitVec x) t) ^ 2) ∂(M x)) t)
      (le_iSup (fun x => ⨆ t : Fin n, ∫⁻ y, ENNReal.ofReal
      ((y t - ContinualCounting.prefixSum (ContinualCounting.bitVec x) t) ^ 2) ∂(M x)) x)
  calc _ ≤ (n : ℝ≥0∞)⁻¹ * ∑ _t : Fin n, maxSE M := by gcongr with t; exact hle t
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (by simp; omega) (by simp), one_mul]

lemma tc_extract (P Q β : ℝ) (hβ : 0 < β) (hQ : 0 ≤ Q) (hgap : Q + 1 / 4 ≤ P) (e : ℝ≥0∞)
    (h : ENNReal.ofReal P ≤ ENNReal.ofReal Q + ENNReal.ofReal β * e) :
    ENNReal.ofReal (1 / (4 * β)) ≤ e := by
  by_cases he : e = ⊤
  · simp [he]
  rw [← ENNReal.ofReal_toReal he] at h ⊢
  have he0 : 0 ≤ e.toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul hβ.le, ← ENNReal.ofReal_add hQ (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma tc_floor (x : ℝ) (hx : 0 < x) :
    x / 2 ≤ ((max 1 ⌊x⌋₊ : ℕ) : ℝ) ∧ ((max 1 ⌊x⌋₊ : ℕ) : ℝ) ≤ max 1 x := by
  rw [Nat.cast_max, Nat.cast_one]
  constructor
  · by_cases h1 : 1 ≤ x
    · have h2 := Nat.lt_floor_add_one x
      have h3 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.one_le_floor_iff x |>.mpr h1
      have : x / 2 ≤ (⌊x⌋₊ : ℝ) := by linarith
      exact le_trans this (le_max_right _ _)
    · push_neg at h1
      exact le_trans (by linarith) (le_max_left _ _)
  · exact max_le_max le_rfl (Nat.floor_le hx.le)

lemma tc_gd (ε δ η U x : ℝ) (k : ℕ) (hε : 0 ≤ ε) (hεη : ε ≤ η) (hδ0 : 0 < δ) (hδη : δ ≤ η)
    (hη : 0 < η) (hU1 : 1 ≤ U) (hUδ : U ≤ 1 + Real.log (η / δ)) (hx : x = U / (256 * η))
    (hk : (k : ℝ) ≤ x) : groupDelta ε δ k ≤ 1 / 4 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsum : ∑ i ∈ Finset.range k, Real.exp ((i : ℝ) * ε) ≤ k * Real.exp ((k : ℝ) * ε) := by
    calc _ ≤ ∑ _i ∈ Finset.range k, Real.exp ((k : ℝ) * ε) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ = _ := by simp
  have hkε : (k : ℝ) * ε ≤ U / 256 := by
    calc (k : ℝ) * ε ≤ x * ε := by nlinarith
      _ = U / 256 * (ε / η) := by rw [hx]; field_simp
      _ ≤ U / 256 * 1 := by gcongr; rw [div_le_one hη]; exact hεη
      _ = _ := by ring
  have hδe : δ ≤ η * Real.exp (1 - U) := by
    have h1 : U - 1 ≤ Real.log (η / δ) := by linarith
    have h2 : Real.exp (U - 1) ≤ η / δ := by
      rw [← Real.exp_log (by positivity : 0 < η / δ)]; exact Real.exp_le_exp.mpr h1
    rw [le_div_iff₀ hδ0] at h2
    have h3 : Real.exp (1 - U) * Real.exp (U - 1) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 - U), Real.exp_pos (U - 1)]
  have hE : Real.exp (1 - U) * Real.exp ((k : ℝ) * ε) ≤ 2 / U := by
    have h1 : Real.exp (1 - U) * Real.exp ((k : ℝ) * ε) ≤ Real.exp (1 - U / 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : U / 2 ≤ Real.exp (U / 2 - 1) := by
      have := Real.add_one_le_exp (U / 2 - 1); linarith
    have h3 : Real.exp (1 - U / 2) * Real.exp (U / 2 - 1) = 1 := by rw [← Real.exp_add]; simp
    rw [le_div_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (1 - U / 2), Real.exp_pos (U / 2 - 1)]
  unfold groupDelta
  calc δ * ∑ i ∈ Finset.range k, Real.exp ((i : ℝ) * ε)
      ≤ δ * (k * Real.exp ((k : ℝ) * ε)) := by gcongr
    _ ≤ (η * Real.exp (1 - U)) * (k * Real.exp ((k : ℝ) * ε)) := by gcongr
    _ = η * k * (Real.exp (1 - U) * Real.exp ((k : ℝ) * ε)) := by ring
    _ ≤ η * x * (2 / U) := by gcongr; exact mul_nonneg hη.le (hk0.trans hk)
    _ = 1 / 128 := by rw [hx]; field_simp; ring
    _ ≤ 1 / 4 := by norm_num

lemma tc_depth (n k : ℕ) (hk1 : 1 ≤ k) (η L U x : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hnη : 0 < (n : ℝ) * η)
    (hLdef : L = Real.log ((n : ℝ) * η)) (hx : x = U / (256 * η)) (hU1 : 1 ≤ U)
    (hUL : U ≤ 1 + L) (hkx : (k : ℝ) ≤ max 1 x) :
    n < k * 4 ^ (Nat.log 4 (n / k) + 1) ∧
      L < (1 + L) / 256 + ((Nat.log 4 (n / k) : ℕ) + 1 : ℝ) * 1.3863 := by
  set H := Nat.log 4 (n / k) with hHdef
  have hlt : n < k * 4 ^ (H + 1) := by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) (n / k)
    rw [← hHdef] at h1
    have h2 := (Nat.div_lt_iff_lt_mul (by omega)).mp h1
    calc n < 4 ^ (H + 1) * k := h2
      _ = _ := mul_comm _ _
  refine ⟨hlt, ?_⟩
  have hltR : (n : ℝ) < k * 4 ^ (H + 1) := by exact_mod_cast hlt
  have hlog4 : Real.log 4 < 1.3863 := by
    have := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hk1x : (k : ℝ) ≤ 1 + x := le_trans hkx (max_le (by linarith) (by linarith))
  have h1 : (n : ℝ) * η < (η + U / 256) * 4 ^ (H + 1) := by
    have : η * (1 + x) = η + U / 256 := by rw [hx]; field_simp
    calc (n : ℝ) * η < (k * 4 ^ (H + 1)) * η := by gcongr
      _ ≤ ((1 + x) * 4 ^ (H + 1)) * η := by gcongr
      _ = _ := by rw [← this]; ring
  have h2 : L < Real.log (η + U / 256) + ((H : ℝ) + 1) * Real.log 4 := by
    rw [hLdef]
    calc Real.log ((n : ℝ) * η) < Real.log ((η + U / 256) * 4 ^ (H + 1)) :=
          Real.log_lt_log hnη h1
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have h3 : Real.log (η + U / 256) ≤ η + U / 256 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h4 : ((H : ℝ) + 1) * Real.log 4 ≤ ((H : ℝ) + 1) * 1.3863 := by gcongr
  linarith

lemma tc_clip (H D : ℝ) (hHpos : 0 < H) (hD8 : 8 ≤ D) (h72 : 72 * D ≤ H) :
    3 / 2 ≤ Real.sqrt (H / (32 * D)) ∧
      4 * Real.sqrt (H / (32 * D)) / Real.sqrt H ≤ 1 / 4 ∧
      H / (32 * Real.sqrt (H / (32 * D)) ^ 2) = D := by
  set a := Real.sqrt (H / (32 * D)) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = H / (32 * D) := Real.sq_sqrt (div_nonneg hHpos.le (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, Real.le_sqrt' (by norm_num), le_div_iff₀ (by positivity)]; nlinarith
  · set r := Real.sqrt H with hr
    have hr2 : r ^ 2 = H := Real.sq_sqrt hHpos.le
    have hrpos : 0 < r := Real.sqrt_pos.mpr hHpos
    have h1 : a ^ 2 ≤ r ^ 2 / 256 := by
      rw [ha2, hr2]
      exact div_le_div_of_nonneg_left hHpos.le (by norm_num) (by linarith)
    have h2 : a ≤ r / 16 := by
      have h3 : a ^ 2 ≤ (r / 16) ^ 2 := by rw [div_pow]; norm_num; linarith
      exact (pow_le_pow_iff_left₀ ha0 (by positivity) (by norm_num)).mp h3
    rw [div_le_iff₀ hrpos]; linarith
  · rw [ha2]; field_simp

lemma tc_R1 (c L U η k H a l s r : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 1769472) (hη : 0 < η)
    (hL : 0 ≤ L) (hl0 : 0 ≤ l) (hl2 : l ^ 2 = L) (hs0 : 0 ≤ s) (hs2 : s ^ 2 = U)
    (hr0 : 0 ≤ r) (hr2 : r ^ 2 = H) (hH2 : L / 2 ≤ H) (hkη : U ≤ 512 * (k * η))
    (hHa : H ≤ 320 * U * a ^ 2) (ha32 : 3 / 2 ≤ a) (hk0 : 0 ≤ k) :
    c * (L * l) * s / η ≤ k * H * (a - 1) / 16 := by
  rw [div_le_iff₀ hη]
  have hH0 : 0 ≤ H := by nlinarith
  have hlr : l ≤ 2 * r := by
    have : l ^ 2 ≤ (2 * r) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ hl0 (by positivity) (by norm_num)).mp this
  have h1 : L * l ≤ 4 * (H * r) := by
    calc L * l ≤ (2 * H) * (2 * r) := by gcongr <;> linarith
      _ = _ := by ring
  have h2 : r ≤ 18 * s * a := by
    have : r ^ 2 ≤ (18 * s * a) ^ 2 := by
      have : (18 * s * a) ^ 2 = 324 * U * a ^ 2 := by rw [← hs2]; ring
      rw [this, hr2]; nlinarith [sq_nonneg a]
    exact (pow_le_pow_iff_left₀ hr0 (by positivity) (by norm_num)).mp this
  have hb1 : s * (L * l) ≤ 4 * H * (s * r) := by
    calc s * (L * l) ≤ s * (4 * (H * r)) := by gcongr
      _ = _ := by ring
  have hb2 : s * r ≤ 18 * U * a := by
    calc s * r ≤ s * (18 * s * a) := by gcongr
      _ = 18 * s ^ 2 * a := by ring
      _ = _ := by rw [hs2]
  have hb3 : U * a ≤ 512 * (k * η) * a := by gcongr
  have hb4 : a ≤ 3 * (a - 1) := by linarith
  have h3 : s * (L * l) ≤ 110592 * (k * η * H * (a - 1)) := by
    calc s * (L * l) ≤ 4 * H * (18 * U * a) := by
          calc _ ≤ 4 * H * (s * r) := hb1
            _ ≤ _ := by gcongr
      _ = 72 * H * (U * a) := by ring
      _ ≤ 72 * H * (512 * (k * η) * a) := by gcongr
      _ = 36864 * (k * η * H) * a := by ring
      _ ≤ 36864 * (k * η * H) * (3 * (a - 1)) := by gcongr
      _ = _ := by ring
  calc c * (L * l) * s ≤ 1 / 1769472 * (L * l) * s := by gcongr
    _ = s * (L * l) / 1769472 := by ring
    _ ≤ 110592 * (k * η * H * (a - 1)) / 1769472 := by gcongr
    _ = _ := by ring

lemma tc_R2 (c L U η k H a : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 386547056640) (hη : 0 < η)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (hH2 : L / 2 ≤ H) (hkη : U ≤ 512 * (k * η))
    (hHa : H ≤ 320 * U * a ^ 2) (ha32 : 3 / 2 ≤ a) :
    c * L ^ 2 * U / η ^ 2 ≤ k ^ 2 * H * (a - 1) ^ 2 / 128 := by
  rw [div_le_iff₀ (by positivity)]
  have hH0 : 0 ≤ H := by linarith
  have h1 : L ^ 2 ≤ 4 * H ^ 2 := by nlinarith
  have h3 : U ^ 2 ≤ 262144 * (k * η) ^ 2 := by nlinarith
  have h4 : a ^ 2 ≤ 9 * (a - 1) ^ 2 := by nlinarith
  have h5 : U * L ^ 2 ≤ 3019898880 * ((k * η) ^ 2 * H * (a - 1) ^ 2) := by
    calc U * L ^ 2 ≤ U * (4 * H ^ 2) := by gcongr
      _ = 4 * H * (U * H) := by ring
      _ ≤ 4 * H * (U * (320 * U * a ^ 2)) := by gcongr
      _ = 1280 * H * (U ^ 2 * a ^ 2) := by ring
      _ ≤ 1280 * H * ((262144 * (k * η) ^ 2) * (9 * (a - 1) ^ 2)) := by gcongr
      _ = _ := by ring
  calc c * L ^ 2 * U ≤ 1 / 386547056640 * L ^ 2 * U := by gcongr
    _ = U * L ^ 2 / 386547056640 := by ring
    _ ≤ 3019898880 * ((k * η) ^ 2 * H * (a - 1) ^ 2) / 386547056640 := by gcongr
    _ = _ := by ring

lemma tc_block (ε δ η U x : ℝ) (k : ℕ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 4) (hεη : ε ≤ η) (hδη : δ ≤ η) (hη : 0 < η) (hU1 : 1 ≤ U)
    (hUδ : 0 < δ → U ≤ 1 + Real.log (η / δ)) (hx : x = U / (256 * η))
    (hkx : (k : ℝ) ≤ max 1 x) (hk1 : 1 ≤ k) :
    (k : ℝ) * ε ≤ U / 256 + 1 ∧ groupDelta ε δ k ≤ 1 / 4 := by
  constructor
  · rcases le_total 1 x with h | h
    · rw [max_eq_right h] at hkx
      have : x * ε ≤ U / 256 := by
        calc x * ε ≤ x * η := by gcongr
          _ = U / 256 := by rw [hx]; field_simp
      nlinarith
    · rw [max_eq_left h] at hkx; nlinarith
  · rcases eq_or_lt_of_le hδ0 with h0 | h0
    · simp [groupDelta, ← h0]
    rcases le_total 1 x with h | h
    · exact tc_gd ε δ η U x k hε0 hεη h0 hδη hη hU1 (hUδ h0) hx (by rwa [max_eq_right h] at hkx)
    · have hk1'' : k = 1 := by
        have : (k : ℝ) ≤ 1 := by rwa [max_eq_left h] at hkx
        have : k ≤ 1 := by exact_mod_cast this
        omega
      rw [hk1'']; simp [groupDelta]; linarith

theorem solution (n : ℕ) (hn : 1 ≤ n) (ε δ : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (hsize : sizeThreshold ≤ (n : ℝ) * max ε δ)
    (M : (Fin n → Bool) → Measure (Fin n → ℝ)) (hM : ∀ x, IsProbabilityMeasure (M x))
    (hDP : ContinualCounting.IsDP M ε δ) :
    let η := max ε δ
    let L := Real.log ((n : ℝ) * η)
    let U := privacyWindow n ε δ
    ENNReal.ofReal (lowerConstant * (L * Real.sqrt L) * Real.sqrt U / η) ≤
        ContinualCounting.linfError M ∧
      meanSE M ≤ maxSE M ∧
      ENNReal.ofReal (lowerConstant * L ^ 2 * U / η ^ 2) ≤ meanSE M := by
  intro η L U
  have hUdef : U = if δ = 0 then 1 + L else 1 + min L (Real.log (η / δ)) := rfl
  have hLdef : L = Real.log ((n : ℝ) * η) := rfl
  have hεη : ε ≤ η := le_max_left _ _
  have hδη : δ ≤ η := le_max_right _ _
  have hη1 : η ≤ 1 := max_le hε1 (by linarith)
  have hsz : Real.exp 5500 ≤ (n : ℝ) * η := hsize
  clear_value η L U
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnη : 0 < (n : ℝ) * η := lt_of_lt_of_le (Real.exp_pos _) hsz
  have hη : 0 < η := by
    by_contra h; push_neg at h; nlinarith
  have hL : 5500 ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hnη]; exact hsz
  have hU1 : 1 ≤ U := by
    rw [hUdef]; split_ifs with hδ
    · linarith
    · have h1 : 0 ≤ Real.log (η / δ) := Real.log_nonneg (by
        rw [le_div_iff₀ (lt_of_le_of_ne hδ0 (Ne.symm hδ))]; linarith)
      have := le_min (show (0 : ℝ) ≤ L by linarith) h1
      linarith
  have hUL : U ≤ 1 + L := by
    rw [hUdef]; split_ifs
    · exact le_rfl
    · linarith [min_le_left L (Real.log (η / δ))]
  have hUδ : 0 < δ → U ≤ 1 + Real.log (η / δ) := by
    intro h0
    rw [hUdef, if_neg h0.ne']; linarith [min_le_right L (Real.log (η / δ))]
  -- the block size k
  set x : ℝ := U / (256 * η) with hx
  have hxpos : 0 < x := by positivity
  obtain ⟨hkx2, hkx⟩ := tc_floor x hxpos
  set k : ℕ := max 1 ⌊x⌋₊ with hkdef
  have hk1 : 1 ≤ k := le_max_left _ _
  obtain ⟨hkε, hgd⟩ := tc_block ε δ η U x k hε0 hε1 hδ0 hδ1 hεη hδη hη hU1 hUδ hx hkx hk1
  have hgd0 : 0 ≤ groupDelta ε δ k :=
    mul_nonneg hδ0 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  -- the depth H
  obtain ⟨hlt, hHlow⟩ := tc_depth n k hk1 η L U x hη hη1 hnη hLdef hx hU1 hUL hkx
  set H : ℕ := Nat.log 4 (n / k) with hHdef
  have hH2 : L / 2 ≤ (H : ℝ) := by linarith
  have hH72 : 72 * (U / 256 + 9) ≤ (H : ℝ) := by linarith
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ H := by linarith
    exact_mod_cast this
  have hHpos : (0 : ℝ) < H := by linarith
  have hq : k * 4 ^ H ≤ n := by
    have hne : n / k ≠ 0 := by
      intro h0; rw [hHdef, h0] at hH1; simp at hH1
    have := Nat.pow_log_le_self 4 hne
    rw [← hHdef] at this
    calc k * 4 ^ H ≤ k * (n / k) := Nat.mul_le_mul_left k this
      _ ≤ n := Nat.mul_div_le n k
  have hq4 : n ≤ 4 * (k * 4 ^ H) := by
    have : k * 4 ^ (H + 1) = 4 * (k * 4 ^ H) := by ring
    omega
  -- the clip level a
  set D : ℝ := (k : ℝ) * ε + 8 with hD
  have hD8 : 8 ≤ D := by
    have : 0 ≤ (k : ℝ) * ε := by positivity
    linarith
  have hDU : D ≤ U / 256 + 9 := by linarith
  obtain ⟨ha32, hA, hHD⟩ := tc_clip H D hHpos hD8 (by linarith)
  set a : ℝ := Real.sqrt (H / (32 * D)) with ha
  have ha2 : a ^ 2 = H / (32 * D) := Real.sq_sqrt (div_nonneg hHpos.le (by linarith))
  have ha1 : 1 < a := by linarith
  have hC : 2 * Real.exp ((k : ℝ) * ε - (H : ℝ) / (32 * a ^ 2)) ≤ 2 / 9 := by
    have h2 : (k : ℝ) * ε - (H : ℝ) / (32 * a ^ 2) = -8 := by rw [hHD, hD]; ring
    rw [h2, Real.exp_neg]
    have h3 : 9 ≤ Real.exp 8 := by have := Real.add_one_le_exp 8; linarith
    have h4 : (Real.exp 8)⁻¹ ≤ 1 / 9 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h3
    linarith
  have hgap : 2 * Real.exp ((k : ℝ) * ε - (H : ℝ) / (32 * a ^ 2)) + groupDelta ε δ k + 1 / 4 ≤
      1 - 4 * a / Real.sqrt H := by linarith
  have hkη : U ≤ 512 * ((k : ℝ) * η) := by
    have : x / 2 * η = U / 512 := by rw [hx]; field_simp; ring
    have h5 : x / 2 * η ≤ (k : ℝ) * η := by gcongr
    linarith
  have hHa : (H : ℝ) ≤ 320 * U * a ^ 2 := by
    have e : (H : ℝ) = 32 * D * a ^ 2 := by rw [ha2]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc0 : 0 ≤ lowerConstant := by unfold lowerConstant; positivity
  refine ⟨?_, tc_mean_le_max hn M, ?_⟩
  · have key := tc_key_linf n H k hn hH1 hk1 hq M hM ε δ hε0 hδ0 hDP a ha1
    have hkH : (0 : ℝ) < (k : ℝ) * H * (a - 1) := by
      have : 0 < a - 1 := by linarith
      positivity
    have ext := tc_extract _ _ _ (by positivity) (by positivity) hgap _ key
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ext
    have e1 : 1 / (4 * (4 / ((k : ℝ) * H * (a - 1)))) = (k : ℝ) * H * (a - 1) / 16 := by
      field_simp; ring
    rw [e1]
    exact tc_R1 lowerConstant L U η k H a (Real.sqrt L) (Real.sqrt U) (Real.sqrt H) hc0
      (by unfold lowerConstant; norm_num) hη (by linarith) (Real.sqrt_nonneg _)
      (Real.sq_sqrt (by linarith)) (Real.sqrt_nonneg _) (Real.sq_sqrt (by linarith))
      (Real.sqrt_nonneg _) (Real.sq_sqrt hHpos.le) hH2 hkη hHa ha32 hk0
  · have key := tc_key_mean n H k hn hH1 hk1 hq hq4 M hM ε δ hε0 hδ0 hDP a ha1
    set γ := 8 / ((k : ℝ) ^ 2 * H * (a - 1) ^ 2) with hγ
    have hγ0 : 0 < γ := by
      have : 0 < a - 1 := by linarith
      positivity
    rw [show ENNReal.ofReal γ * (4 * meanSE M) = ENNReal.ofReal (γ * 4) * meanSE M by
      rw [ENNReal.ofReal_mul hγ0.le, ENNReal.ofReal_ofNat, mul_assoc]] at key
    have ext := tc_extract _ _ _ (by positivity) (by positivity) hgap _ key
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ext
    have e1 : 1 / (4 * (γ * 4)) = (k : ℝ) ^ 2 * H * (a - 1) ^ 2 / 128 := by
      rw [hγ]; field_simp; ring
    rw [e1]
    exact tc_R2 lowerConstant L U η k H a hc0 (by unfold lowerConstant; norm_num) hη
      (by linarith) (by linarith) hH2 hkη hHa ha32
