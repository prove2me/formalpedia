-- Prove2me | solution 1 for DynThreshRD.sparse_rates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:57:41.860891+00:00
-- url     : https://prove2.me/submissions/225bb68e-4180-47e7-ad5f-7cfce9133ccc

import Definitions.hex_80.hex_b5.Def_DynThreshRD_SparseDesign
open DynThreshRD DynThreshRD.SparseDesign Filter Asymptotics
open scoped Topology
noncomputable section
private lemma epoch_gt (k : ℕ) : 0 < epoch k := by cases k <;> simp [epoch]
private lemma epoch_strict : StrictMono epoch := by
  apply strictMono_nat_of_lt_succ
  intro k
  change epoch k < 2^(6*epoch k)
  exact (Nat.lt_two_pow_self (n := epoch k)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem solution :
    (∀ n, 0 < bandwidth n) ∧
    bandwidth =O[atTop] (fun n : ℕ => (n:ℝ)^(-(1:ℝ)/5)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*bandwidth n) atTop atTop ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (3/5+ε)*Real.log (n:ℝ)/Real.log (1/2:ℝ)⁻¹ ≤ n) ∧
    (fun n : ℕ => ((n:ℝ)+1)*(1/2:ℝ)^(n+1)) =o[atTop] (fun n => bandwidth n ^ 3) ∧
    Tendsto size atTop atTop ∧ ∀ k, bandwidth (size k) = width (epoch k) ∧
      Real.sqrt ((size k:ℝ)*bandwidth (size k)) = (width (epoch k)^2)⁻¹ ∧
      size k + 1 < epoch (k+1) := by
  have heq : bandwidth =ᶠ[atTop] (fun n : ℕ => (n:ℝ)^(-(1:ℝ)/5)) :=
    (eventually_gt_atTop 0).mono fun n hn => if_neg hn.ne'
  refine ⟨fun n => ?_,heq.isBigO,?_,?_,?_,?_,?_⟩
  · unfold bandwidth; split_ifs with h
    · norm_num
    · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) _
  · have H := (tendsto_rpow_atTop (y := (4:ℝ)/5) (by norm_num)).comp tendsto_natCast_atTop_atTop
    apply H.congr'
    filter_upwards [heq,eventually_gt_atTop 0] with n hn hp
    rw [Function.comp_apply,hn,show (4:ℝ)/5=1+(-(1:ℝ)/5) by norm_num,Real.rpow_add (Nat.cast_pos.mpr hp),Real.rpow_one]
  · refine ⟨2/5,by norm_num,?_⟩
    have H := (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).bound
      (Real.log_pos (show 1 < (2:ℝ) by norm_num))
    filter_upwards [H,eventually_ge_atTop 1] with n hn hp
    simp only [Function.comp_apply,id_eq,Real.norm_eq_abs] at hn
    norm_num only [show (3/5:ℝ)+2/5=1 by norm_num,one_mul,inv_div,div_one]
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),mul_comm] using (le_abs_self _).trans hn
  · have base := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (k := 3) (r := (2:ℝ)) (by norm_num)
    rw [Asymptotics.isLittleO_iff_tendsto'] 
    · apply squeeze_zero_norm' _ (base.tendsto_div_nhds_zero)
      filter_upwards [heq,eventually_ge_atTop 1] with n hn hp
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hp
      have hp' : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
      rw [hn]
      simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)*(1/2:ℝ)^(n+1)/((n:ℝ)^(-(1:ℝ)/5))^3)]
      rw [← Real.rpow_mul_natCast hp'.le]
      norm_num only [Nat.cast_ofNat,show (-(1:ℝ)/5)*3=-(3/5:ℝ) by norm_num]
      rw [Real.rpow_neg hp'.le,div_inv_eq_mul,one_div,inv_pow,pow_succ]
      have hpow := Real.rpow_le_rpow_of_exponent_le hn1 (show (3:ℝ)/5 ≤ 2 by norm_num)
      rw [Real.rpow_two] at hpow
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ (n:ℝ)+1 by positivity)]
    · filter_upwards [heq,eventually_gt_atTop 0] with n hn hp
      rw [hn]; intro hzero; exact False.elim ((by positivity : ((n:ℝ)^(-(1:ℝ)/5))^3 ≠ 0) hzero)
  · apply tendsto_atTop_mono (f := epoch) _ epoch_strict.tendsto_atTop
    intro k
    exact (Nat.lt_two_pow_self (n := epoch k)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · intro k
    let t := epoch k
    have hcast : (size k : ℝ) = (2:ℝ)^(5*t) := by simp [size,t]
    have he : bandwidth (size k) = width t := by
      rw [bandwidth,if_neg (by simp [size]),hcast]
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
      have ee : ((5*t:ℕ):ℝ) * (-(1:ℝ)/5) = -(t:ℝ) := by push_cast; ring
      rw [ee,Real.rpow_neg (by norm_num),Real.rpow_natCast]
      simp [width]
    refine ⟨he,?_,?_⟩
    · change Real.sqrt ((size k:ℝ)*bandwidth (size k)) = (width t^2)⁻¹
      rw [he,hcast]
      have hwd : width t = ((2:ℝ)^t)⁻¹ := by simp [width]
      rw [hwd,Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),Nat.mul_comm 5 t,pow_mul]
      field_simp
    · change 2^(5*t)+1 < 2^(6*t)
      have hh := epoch_gt k
      have he' : 6*t=5*t+t := by omega
      rw [he',pow_add]
      have h2 : 2 ≤ 2^t := (Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ t from hh))
      have h3 : 1 < 2^(5*t) := one_lt_pow₀ (by decide) (by omega)
      nlinarith
