-- Prove2me | solution 1 for OpenProblems.QEDE018.WindowCount.windowBound_eventually_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:45:01.760513+00:00
-- url     : https://prove2.me/submissions/78f30656-39a6-46c2-b403-b3a372a79099

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window

/-!
For a fixed support size the boundary allowance eventually vanishes. The remaining terms
decay with the reciprocal square root of the colour count. A summable geometric majorant
controls the sum as the window grows.
-/

namespace OpenProblems.QEDE018.WindowCount
open scoped BigOperators
open Filter Topology

private theorem window_scale {w : ℝ} (hw : 1 ≤ w) :
    ∀ᶠ c : ℕ in Filter.atTop, ∃ z : ℝ, w ≤ z ∧ (c : ℝ) = z ^ (400 : ℕ) ∧
      z ^ (4 : ℕ) ≤ (radius c : ℝ) ∧ (radius c : ℝ) ≤ 2 * z ^ (4 : ℕ) := by
  filter_upwards [Filter.eventually_ge_atTop ⌈w ^ (400 : ℕ)⌉₊] with c hc
  have hcw : w ^ (400 : ℕ) ≤ (c : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hc)
  have hw0 : 0 ≤ w := by linarith
  have hc0 : 0 ≤ (c : ℝ) := Nat.cast_nonneg c
  let z := (c : ℝ) ^ (1 / 400 : ℝ)
  have hz : w ≤ z := by
    have h := Real.rpow_le_rpow (pow_nonneg hw0 400) hcw (by norm_num : (0 : ℝ) ≤ 1 / 400)
    rw [← Real.rpow_natCast_mul hw0] at h
    norm_num at h
    simpa only [Real.rpow_one] using h
  have hz1 : 1 ≤ z := hw.trans hz
  have hcp : (c : ℝ) = z ^ (400 : ℕ) := by
    dsimp [z]
    rw [← Real.rpow_mul_natCast hc0]
    norm_num
  have hr : (c : ℝ) ^ (1 / 100 : ℝ) = z ^ (4 : ℕ) := by
    dsimp [z]
    rw [← Real.rpow_mul_natCast hc0]
    norm_num
  have hz4 : (1 : ℝ) ≤ z ^ (4 : ℕ) := one_le_pow₀ hz1
  refine ⟨z, hz, hcp, ?_, ?_⟩
  · unfold radius
    rw [hr]
    exact Nat.le_ceil _
  · unfold radius
    rw [hr]
    have h := Nat.ceil_lt_add_one (pow_nonneg (by linarith : 0 ≤ z) 4)
    linarith

private theorem window_area_bound {c : ℕ} {z : ℝ} (hz : 1 ≤ z)
    (hr : (radius c : ℝ) ≤ 2 * z ^ (4 : ℕ)) :
    (area (radius c) : ℝ) ≤ 25 * z ^ (8 : ℕ) := by
  have hz4 : (1 : ℝ) ≤ z ^ (4 : ℕ) := one_le_pow₀ hz
  have h : 2 * (radius c : ℝ) + 1 ≤ 5 * z ^ (4 : ℕ) := by linarith
  unfold area
  push_cast
  calc
    _ ≤ (5 * z ^ (4 : ℕ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) h 2
    _ = _ := by ring

private theorem window_boundary_bound {c : ℕ} {z : ℝ} (hz : 1 ≤ z)
    (hr₁ : z ^ (4 : ℕ) ≤ (radius c : ℝ))
    (hr₂ : (radius c : ℝ) ≤ 2 * z ^ (4 : ℕ)) :
    0 ≤ boundaryRate (radius c) ∧ boundaryRate (radius c) * z ^ (2 : ℕ) ≤ 33 := by
  have hz0 : 0 < z := by linarith
  have hM : (1 : ℝ) ≤ (area (radius c) : ℝ) := by
    unfold area
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (radius c)]
  have hlog := Real.log_le_log (by linarith : 0 < (area (radius c) : ℝ))
    (window_area_bound hz hr₂)
  rw [Real.log_mul (x := 25) (by norm_num) (by positivity), Real.log_pow] at hlog
  norm_num at hlog
  have hlog25 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25)
  have hlogz := Real.log_le_sub_one_of_pos hz0
  have hlogM : Real.log (area (radius c) : ℝ) ≤ 33 * z := by linarith
  have hr0 : 0 < (radius c : ℝ) := (pow_pos hz0 4).trans_le hr₁
  constructor
  · exact div_nonneg (Real.log_nonneg hM) hr0.le
  · unfold boundaryRate
    rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
    calc
      _ ≤ (33 * z) * z ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hlogM (sq_nonneg z)
      _ = 33 * z ^ (3 : ℕ) := by ring
      _ ≤ 33 * z ^ (4 : ℕ) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hr₁ (by norm_num)

/-- The boundary rate tends uniformly to zero with the growing window radius. -/
private theorem boundaryRate_radius_tendsto :
    Filter.Tendsto (fun c : ℕ => boundaryRate (radius c)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [window_scale (w := max 1 (34 / ε)) (le_max_left _ _)] with c hc
  obtain ⟨z, hz, _, hr₁, hr₂⟩ := hc
  have hz1 : 1 ≤ z := (le_max_left _ _).trans hz
  have hεz : 34 ≤ ε * z := by
    have h := (le_max_right (1 : ℝ) (34 / ε)).trans hz
    rw [div_le_iff₀ hε] at h
    linarith
  obtain ⟨hη0, hη⟩ := window_boundary_bound hz1 hr₁ hr₂
  have hzle : z ≤ z ^ (2 : ℕ) := by nlinarith
  have hηz : boundaryRate (radius c) * z ≤ 33 :=
    (mul_le_mul_of_nonneg_left hzle hη0).trans hη
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hη0]
  by_contra! hn
  have h := mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ z)
  linarith

/-- For all sizes up to the window area, the collision factor and the
boundary logarithm are eventually bounded by the specified thresholds. -/
private theorem window_parameters {t : ℝ} (ht : 0 < t) :
    ∀ᶠ c : ℕ in Filter.atTop, ∀ m : ℕ, 1 ≤ m → m ≤ area (radius c) →
      ((8 : ℝ)*m)^12 / Real.sqrt (c:ℝ) ≤ 1 ∧
      Real.log (((8 : ℝ)*m)^17*(c:ℝ)^2) * boundaryRate (radius c) ≤ t := by
  filter_upwards [window_scale (w := max (200 ^ (12 : ℕ) : ℝ) (143088 / t))
    (le_trans (by norm_num) (le_max_left _ _))] with c hc
  obtain ⟨z, hz, hcp, hr₁, hr₂⟩ := hc
  have hzBig := (le_max_left (200 ^ (12 : ℕ) : ℝ) (143088 / t)).trans hz
  have hz1 : 1 ≤ z := le_trans (by norm_num) hzBig
  have hz0 : 0 < z := by linarith
  have htz : 143088 ≤ t * z := by
    have h := (le_max_right (200 ^ (12 : ℕ) : ℝ) (143088 / t)).trans hz
    rw [div_le_iff₀ ht] at h
    linarith
  have hc0 : 0 < (c : ℝ) := by rw [hcp]; positivity
  obtain ⟨hη0, hη⟩ := window_boundary_bound hz1 hr₁ hr₂
  intro m hm hM
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmB : (8 : ℝ) * m ≤ 200 * z ^ (8 : ℕ) := by
    have h := (Nat.cast_le.mpr hM).trans (window_area_bound hz1 hr₂)
    linarith
  constructor
  · have hs : Real.sqrt (c : ℝ) = z ^ (200 : ℕ) := by
      rw [hcp, show z ^ (400 : ℕ) = (z ^ (200 : ℕ)) ^ (2 : ℕ) by ring,
        Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
    rw [hs, div_le_iff₀ (by positivity), one_mul]
    calc
      _ ≤ (200 * z ^ (8 : ℕ)) ^ (12 : ℕ) := pow_le_pow_left₀ (by positivity) hmB 12
      _ = 200 ^ (12 : ℕ) * z ^ (96 : ℕ) := by ring
      _ ≤ z * z ^ (96 : ℕ) := mul_le_mul_of_nonneg_right hzBig (by positivity)
      _ = z ^ (97 : ℕ) := by ring
      _ ≤ z ^ (200 : ℕ) := pow_le_pow_right₀ hz1 (by decide)
  · have hlogm := Real.log_le_log (by positivity : 0 < (8 : ℝ) * m) hmB
    rw [Real.log_mul (x := 200) (by norm_num) (by positivity), Real.log_pow] at hlogm
    norm_num at hlogm
    have hlog200 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200)
    have hlogz := Real.log_le_sub_one_of_pos hz0
    have hlogc : Real.log (c : ℝ) = 400 * Real.log z := by rw [hcp, Real.log_pow]; norm_num
    have hlog : Real.log (((8 : ℝ)*m)^17*(c:ℝ)^2) ≤ 4336 * z := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, hlogc]
      norm_num
      linarith
    have hp := mul_le_mul_of_nonneg_right hlog hη0
    have hzz : (boundaryRate (radius c) * z) * z ≤ 33 := by
      calc
        _ = boundaryRate (radius c) * z ^ (2 : ℕ) := by ring
        _ ≤ _ := hη
    have hfinal : (4336 * z * boundaryRate (radius c)) * z ≤ t * z := by
      calc
        _ = 4336 * ((boundaryRate (radius c) * z) * z) := by ring
        _ ≤ 4336 * 33 := mul_le_mul_of_nonneg_left hzz (by norm_num)
        _ ≤ _ := by norm_num; exact htz
    apply hp.trans
    exact le_of_not_gt (fun h => (not_lt_of_ge hfinal) (mul_lt_mul_of_pos_right h hz0))


/-- An exponential with any strictly larger base eventually dominates the profile cost. -/
private theorem eventually_profile_geometric {q s : ℝ} (hq : 0 < q) (hqs : q < s) :
    ∀ᶠ m : ℕ in atTop, (profileBound m : ℝ) * q ^ m ≤ s ^ m := by
  have hs : 0 < s := hq.trans hqs
  have hdiff : 0 < Real.log s - Real.log q :=
    sub_pos.mpr (Real.log_lt_log hq hqs)
  let a := (Real.log s - Real.log q) / 8
  have ha : 0 < a := div_pos hdiff (by norm_num)
  have ht : Tendsto (fun m : ℕ => Real.sqrt ((m : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (Real.isLittleO_log_id_atTop.def ha),
    eventually_ge_atTop (1 : ℕ)] with m hm hm1
  change ‖Real.log (Real.sqrt ((m : ℝ) + 1))‖ ≤
    a * ‖Real.sqrt ((m : ℝ) + 1)‖ at hm
  have hnm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsp := Real.sqrt_pos.mpr hmp
  have hlog : Real.log ((m : ℝ) + 1) ≤ 2 * a * Real.sqrt ((m : ℝ) + 1) := by
    have heq : Real.log ((m : ℝ) + 1) = 2 * Real.log (Real.sqrt ((m : ℝ) + 1)) := by
      conv_lhs => rw [← Real.sq_sqrt hmp.le, Real.log_pow]
      norm_num
    rw [heq]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsp] at hm
    have hh := (le_abs_self (Real.log (Real.sqrt ((m : ℝ) + 1)))).trans
      hm
    linarith
  have hnat : (m.sqrt : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := by
    apply (Real.le_sqrt (by positivity) hmp.le).2
    have hh : ((m.sqrt : ℝ) ^ 2) ≤ (m : ℝ) := by exact_mod_cast Nat.sqrt_le' m
    linarith
  have hlogp : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
  unfold profileBound
  push_cast
  apply (Real.log_le_log_iff (by positivity) (by positivity)).1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  have hprod := mul_le_mul_of_nonneg_right hnat hlogp
  have hprod' := mul_le_mul_of_nonneg_left hlog hsp.le
  have hsq := Real.sq_sqrt hmp.le
  calc
    _ ≤ 2 * Real.sqrt ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) +
        (m : ℝ) * Real.log q := by linarith
    _ ≤ 4 * a * ((m : ℝ) + 1) + (m : ℝ) * Real.log q := by
      nlinarith [hprod', congrArg (fun x : ℝ => a * x) hsq]
    _ ≤ (m : ℝ) * Real.log s := by
      have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 2 * (m : ℝ) by linarith) ha.le
      dsimp [a] at *
      nlinarith

/-- The polynomially weighted profile bound is summable for every base in `(0,1)`. -/
private theorem summable_profile_majorant {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Summable (fun m : ℕ => (2 : ℝ) * (4 * (m : ℝ) + 1) * (profileBound m : ℝ) * q ^ m) := by
  let s := (q + 1) / 2
  have hqs : q < s := by dsimp [s]; linarith
  have hs : 0 < s := hq.trans hqs
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hsnorm : ‖s‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hs]
  have hsum1 : Summable (fun m : ℕ => (m : ℝ) * s ^ m) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hsnorm
  have hsum0 := summable_geometric_of_lt_one hs.le hs1
  have hsum : Summable (fun m : ℕ => (2 : ℝ) * (4 * (m : ℝ) + 1) * s ^ m) :=
    ((hsum1.mul_left 8).add (hsum0.mul_left 2)).congr (fun m => by ring)
  apply hsum.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_profile_geometric hq hqs] with m hm
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ = (2 : ℝ) * (4 * (m : ℝ) + 1) * ((profileBound m : ℝ) * q ^ m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

private noncomputable def excessSum (l : ℝ) (c m D a : ℕ) : ℝ :=
  ∑ e ∈ Finset.Icc a (4 * m), stratum l c m D e

/-- Contribution of support size `m`, extended by zero outside the window. -/
private noncomputable def windowRow (l : ℝ) (c m : ℕ) : ℝ :=
  if m ∈ Finset.Icc 1 (area (radius c)) then
    (if 1 ≤ allowance (radius c) m then excessSum l c m (allowance (radius c) m) 0 else 0) +
      excessSum l c m 0 2
  else 0

private theorem excessSum_nonneg {l : ℝ} (hl : 0 ≤ l) (c m D a : ℕ) :
    0 ≤ excessSum l c m D a := by
  unfold excessSum
  exact Finset.sum_nonneg fun e _ => by unfold stratum; positivity

private theorem excessSum_le {l q : ℝ} {c m D : ℕ} (a : ℕ) (hl : 0 ≤ l)
    (hx : (8 * (m : ℝ)) ^ 12 / Real.sqrt c ≤ 1)
    (hD : l ^ m * ((8 * (m : ℝ)) ^ 17 * (c : ℝ) ^ 2) ^ D ≤ q ^ m) :
    excessSum l c m D a ≤ (4 * (m : ℝ) + 1) * (profileBound m : ℝ) * q ^ m := by
  have hp : 0 ≤ (profileBound m : ℝ) := Nat.cast_nonneg _
  have hq : 0 ≤ q ^ m := le_trans (by positivity) hD
  have hcard : ((Finset.Icc a (4 * m)).card : ℝ) ≤ 4 * (m : ℝ) + 1 := by
    rw [Nat.card_Icc]
    exact_mod_cast Nat.sub_le (4 * m + 1) a
  calc
    excessSum l c m D a ≤ ∑ _e ∈ Finset.Icc a (4*m), (profileBound m : ℝ) * q ^ m := by
      apply Finset.sum_le_sum
      intro e _
      unfold stratum
      rw [mul_assoc (profileBound m : ℝ) (l ^ m)]
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hx)).trans
        (mul_le_mul_of_nonneg_left hD hp)
    _ = ((Finset.Icc a (4*m)).card : ℝ) * ((profileBound m : ℝ) * q ^ m) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hp hq)

/-- A small logarithmic boundary cost allows the density to increase from `l` to `q`. -/
private theorem allowance_cost_le {l q : ℝ} {c m : ℕ} (hl : 0 < l) (hq : 0 < q)
    (hc : 1 ≤ c) (hm : 1 ≤ m)
    (hlog : Real.log ((8 * (m : ℝ)) ^ 17 * (c : ℝ) ^ 2) * boundaryRate (radius c)
      ≤ Real.log (q / l)) :
    l ^ m * ((8 * (m : ℝ)) ^ 17 * (c : ℝ) ^ 2) ^ allowance (radius c) m ≤ q ^ m := by
  let B := (8 * (m : ℝ)) ^ 17 * (c : ℝ) ^ 2
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hc' : 1 ≤ (c : ℝ) := by exact_mod_cast hc
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hc')
  have hη : 0 ≤ boundaryRate (radius c) := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ area (radius c) by unfold area; exact one_le_pow₀ (by omega))
  have hfloor : (allowance (radius c) m : ℝ) ≤ boundaryRate (radius c) * m :=
    Nat.floor_le (mul_nonneg hη (Nat.cast_nonneg _))
  have hpow : B ^ allowance (radius c) m ≤ (q / l) ^ m := by
    apply (Real.log_le_log_iff (pow_pos (zero_lt_one.trans_le hB) _) (pow_pos (div_pos hq hl) _)).mp
    rw [Real.log_pow, Real.log_pow]
    calc
      _ ≤ (boundaryRate (radius c) * m) * Real.log B :=
        mul_le_mul_of_nonneg_right hfloor (Real.log_nonneg hB)
      _ = (Real.log B * boundaryRate (radius c)) * m := by ring
      _ ≤ _ := by simpa only [mul_comm (Real.log (q/l))] using
                    mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg m)
  calc
    _ ≤ l ^ m * (q / l) ^ m := mul_le_mul_of_nonneg_left hpow (pow_nonneg hl.le _)
    _ = _ := by rw [← mul_pow]; congr 1; field_simp

private theorem excessSum_tendsto (l : ℝ) (m : ℕ) :
    Tendsto (fun c : ℕ => excessSum l c m 0 2) atTop (𝓝 0) := by
  have hx := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop
    ((8 * (m : ℝ)) ^ 12)
  have he (e : ℕ) (he : e ∈ Finset.Icc 2 (4*m)) :
      Tendsto (fun c : ℕ => stratum l c m 0 e) atTop (𝓝 0) := by
    have he' : e ≠ 0 := by have := (Finset.mem_Icc.mp he).1; omega
    simpa only [stratum, pow_zero, mul_one, Function.comp_apply, zero_pow he', mul_zero]
      using (hx.pow e).const_mul ((profileBound m : ℝ) * l ^ m)
  simpa only [excessSum, Finset.sum_const_zero] using tendsto_finsetSum _ he

private theorem windowRow_tendsto {l : ℝ} (hl : 0 < l) (m : ℕ) :
    Tendsto (fun c : ℕ => windowRow l c m) atTop (𝓝 0) := by
  have hη : Tendsto (fun c : ℕ => boundaryRate (radius c) * m) atTop (𝓝 0) := by
    simpa only [zero_mul] using boundaryRate_radius_tendsto.mul_const (m : ℝ)
  apply squeeze_zero' _ _ (excessSum_tendsto l m)
  · filter_upwards with c
    unfold windowRow
    split_ifs
    · exact add_nonneg (excessSum_nonneg hl.le ..) (excessSum_nonneg hl.le ..)
    · exact add_nonneg le_rfl (excessSum_nonneg hl.le ..)
    · exact le_rfl
  · filter_upwards [hη.eventually_lt_const zero_lt_one] with c hc
    have hD : allowance (radius c) m = 0 := Nat.floor_eq_zero.mpr hc
    have hnot : ¬ 1 ≤ allowance (radius c) m := by omega
    simp only [windowRow, if_neg hnot, zero_add]
    split_ifs
    · exact le_rfl
    · exact excessSum_nonneg hl.le ..

private theorem windowRow_dominated {l q : ℝ} (hl : 0 < l) (hlq : l < q) :
    ∀ᶠ c : ℕ in atTop, ∀ m, ‖windowRow l c m‖ ≤
      2 * (4 * (m : ℝ) + 1) * (profileBound m : ℝ) * q ^ m := by
  have hq := hl.trans hlq
  have ht := Real.log_pos ((one_lt_div hl).mpr hlq)
  filter_upwards [window_parameters ht, eventually_ge_atTop 1] with c hparam hc m
  let A := (4 * (m : ℝ) + 1) * (profileBound m : ℝ) * q ^ m
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hrow : 0 ≤ windowRow l c m ∧ windowRow l c m ≤ A + A := by
    unfold windowRow
    split
    · rename_i h
      obtain ⟨hm,hM⟩ := Finset.mem_Icc.mp h
      obtain ⟨hx,hlog⟩ := hparam m hm hM
      have hzero : l ^ m * ((8 * (m : ℝ)) ^ 17 * (c : ℝ) ^ 2) ^ 0 ≤ q ^ m := by
        simpa only [pow_zero, mul_one] using pow_le_pow_left₀ hl.le hlq.le m
      have htail := excessSum_le 2 hl.le hx hzero
      split
      · exact ⟨add_nonneg (excessSum_nonneg hl.le ..) (excessSum_nonneg hl.le ..),
          add_le_add (excessSum_le 0 hl.le hx (allowance_cost_le hl hq hc hm hlog)) htail⟩
      · exact ⟨add_nonneg le_rfl (excessSum_nonneg hl.le ..), add_le_add hA htail⟩
    · exact ⟨le_rfl, add_nonneg hA hA⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hrow.1]
  exact hrow.2.trans_eq (by dsimp [A]; ring)

/-- At subcritical density the total window bound tends below every positive tolerance. -/
theorem windowBound_eventually_le (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → windowBound l c (radius c) ≤ δ := by
  let q := (l + 1) / 2
  have hlq : l < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hlim := tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0 : ℝ))
    (summable_profile_majorant (hl0.trans hlq) hq1) (windowRow_tendsto hl0)
    (windowRow_dominated hl0 hlq)
  rw [tsum_zero] at hlim
  apply eventually_atTop.1
  filter_upwards [hlim.eventually_le_const hδ] with c hc
  rw [tsum_eq_sum (f := windowRow l c) (s := Finset.Icc 1 (area (radius c)))
    (fun m hm => if_neg hm : ∀ m ∉ Finset.Icc 1 (area (radius c)), windowRow l c m = 0)] at hc
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_)) hc
  exact (if_pos hm).symm

end OpenProblems.QEDE018.WindowCount

open OpenProblems.QEDE018 OpenProblems.QEDE018.WindowCount in
theorem solution (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → windowBound l c (radius c) ≤ δ :=
  windowBound_eventually_le l hl0 hl1 δ hδ
