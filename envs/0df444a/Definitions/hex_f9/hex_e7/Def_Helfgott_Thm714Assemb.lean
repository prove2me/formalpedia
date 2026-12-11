-- Prove2me | Definitions.hex_f9.hex_e7.Def_Helfgott_Thm714Assemb
-- name    : Helfgott_Thm714Assemb
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T10:29:44.504465+00:00
-- url     : https://prove2.me/theorems/f9e7ead9-6599-5a04-bf5f-8de8085313ce
-- title:
--   Helfgott Thm 7.1.4 assembly layer (Cor713 numerics + Thm714 lemmas)
-- statement:
--   Helfgott Thm 7.1.4 assembly layer (Cor713 numerics + Thm714 lemmas). Inlined from tgclone Cor713.lean / Thm714.lean / EtaPlusCg.lean.
-- source:
--   tgclone/TG/TernaryGoldbach (Cor713 + Thm714 + EtaPlusCg), pinned Mathlib 0df444a

import Mathlib
import Definitions.hex_5f.hex_0f.Def_Helfgott_Prop942BookV4
open Real MeasureTheory FourierTransform Set
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Explicit

open TernaryGoldbach.MajorArcs (gC gL hBase_div_eq)
open TernaryGoldbach.Helfgott (hBase)

theorem hBase_nonneg (t : ℝ) : 0 ≤ hBase t := by
  unfold hBase
  split_ifs with h
  · have : 0 ≤ 2 - t := by linarith [h.2]
    have : 0 ≤ t := h.1
    positivity
  · exact le_rfl

theorem Cg_eq_integral : Cg = ∫ t in (0:ℝ)..2, t * (2 - t) ^ 3 * Real.exp (t - 1 / 2) := by
  have e1 : ∀ u, ‖gC u‖ = Real.exp u • (hBase (Real.exp u) / Real.exp u) := by
    intro u
    rw [gC, Complex.norm_real, Real.norm_eq_abs, gL, abs_of_nonneg (hBase_nonneg _), smul_eq_mul]
    field_simp
  rw [Cg]
  simp_rw [e1]
  rw [integral_comp_exp_book (fun y : ℝ => hBase y / y)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t (ht : 0 < t) => MajorArcs.hBase_div_eq ht),
    setIntegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by norm_num)]
  have hs : Ioi (0:ℝ) ∩ Icc 0 2 = Ioc 0 2 := by
    ext t
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, (le_of_lt h1), h3⟩
  rw [hs]

theorem Cg_eq : Cg = 92 * Real.exp (-(1 / 2)) - 12 * Real.exp (3 / 2) := by
  rw [Cg_eq_integral]
  set F : ℝ → ℝ := fun t => (-t ^ 4 + 10 * t ^ 3 - 42 * t ^ 2 + 92 * t - 92) * Real.exp (t - 1 / 2)
  have hF : ∀ t, HasDerivAt F (t * (2 - t) ^ 3 * Real.exp (t - 1 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 4 + 10 * t ^ 3 - 42 * t ^ 2 + 92 * t - 92)
        (-(4 * t ^ 3) + 10 * (3 * t ^ 2) - 42 * (2 * t) + 92) t := by
      have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * t ^ 3) t := by
        convert hasDerivAt_pow 4 t using 1 <;> try rfl <;> norm_num
      have h3 : HasDerivAt (fun x : ℝ => 10 * x ^ 3) (10 * (3 * t ^ 2)) t := by
        convert (hasDerivAt_pow 3 t).const_mul (10:ℝ) using 1 <;> try rfl <;> norm_num
      have h2 : HasDerivAt (fun x : ℝ => 42 * x ^ 2) (42 * (2 * t)) t := by
        simpa [show (2:ℕ)-1 = 1 by decide, pow_one, mul_assoc] using
          (hasDerivAt_pow 2 t).const_mul (42:ℝ)
      have h1' : HasDerivAt (fun x : ℝ => 92 * x) 92 t := by
        simpa using (hasDerivAt_id t).const_mul (92:ℝ)
      have this := (((h4.neg.add h3).sub h2).add h1').sub_const (92:ℝ)
      convert this using 1 <;> try rfl <;> (try funext u <;> ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t - 1 / 2)) (Real.exp (t - 1 / 2)) t := by
      have := ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).exp
      simpa using this
    have hpr := h1.mul h2
    change @HasDerivAt ℝ _ ℝ Real.normedAddCommGroup.toAddCommGroup
      RCLike.toInnerProductSpaceReal.toModule _ _ F (t * (2 - t) ^ 3 * Real.exp (t - 1 / 2)) t
    convert hpr using 4
    all_goals first | rfl | ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    ((by fun_prop : Continuous fun t : ℝ => t * (2 - t) ^ 3 * Real.exp (t - 1 / 2)).intervalIntegrable _ _)]
  simp only [F]
  norm_num
  ring

theorem Cg_le : Cg ≤ 2.03 := by
  rw [Cg_eq]
  have hs : (1.648721 : ℝ) ≤ Real.exp (1 / 2) := by
    have := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 / 2 by norm_num) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
  have he := Real.exp_one_gt_d9
  have h32 : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have hm : Real.exp (-(1 / 2)) = (Real.exp (1 / 2))⁻¹ := Real.exp_neg _
  rw [h32, hm]
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hinv : (Real.exp (1 / 2))⁻¹ ≤ 1 / 1.648721 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hs
  nlinarith

theorem two_aH_le : 2 * aH ≤ 63.662 := by
  have h := two_pi_aH
  have hpi := Real.pi_gt_d6
  have ha := aH_pos
  nlinarith

theorem cA_le : Cg * (2 * aH) ≤ 129.24 := by
  have := Cg_le; have := two_aH_le; have := Cg_nonneg; have := aH_pos
  nlinarith

theorem cA_nonneg : 0 ≤ Cg * (2 * aH) := by
  have := Cg_nonneg; have := aH_pos; positivity

theorem DN_nonneg_local (N : ℕ) [NeZero N] : 0 ≤ DN N := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h9 : (1:ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ hN1
  apply Real.log_nonneg
  rw [le_div_iff₀ (by norm_num)]
  nlinarith



end TernaryGoldbach.Explicit

namespace TernaryGoldbach.MajorArcs

open TernaryGoldbach (e Schar)
open TernaryGoldbach.Helfgott (etaPlus)
open TernaryGoldbach.Explicit (Cg aH Z3g ZLg E1g E2g c3g BP BPz2 EB EA E0b rhoB rhoA VgL DN thP thetaD Jl ZL Z3 c3 cA_le cA_nonneg DN_nonneg_local)

theorem exp_ge_taylor {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i / i.factorial ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx n

theorem exp_nat_ge (k : ℕ) : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k

theorem exp_split_ge (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (2.7182818283 : ℝ) ^ k * ∑ i ∈ Finset.range n, u ^ i / i.factorial ≤ Real.exp (k + u) := by
  rw [Real.exp_add]
  exact mul_le_mul (exp_nat_ge k) (exp_ge_taylor hu n) (Finset.sum_nonneg fun i _ => by positivity)
    (Real.exp_pos _).le

theorem log_3e5_le : Real.log 300000 ≤ 12.62 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := exp_split_ge 12 (u := 0.62) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h ⊢; linarith

theorem mul_exp_anti {c t₀ t : ℝ} (hc : 0 < c) (ht₀ : 1 ≤ c * t₀) (ht : t₀ ≤ t) :
    t * Real.exp (-(c * t)) ≤ t₀ * Real.exp (-(c * t₀)) := by
  have ht₀0 : 0 < t₀ := by
    by_contra h; push Not at h; nlinarith
  have h1 : Real.exp (-(c * t)) = Real.exp (-(c * t₀)) * Real.exp (-(c * (t - t₀))) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 1 + c * (t - t₀) ≤ Real.exp (c * (t - t₀)) := by
    have := Real.add_one_le_exp (c * (t - t₀)); linarith
  have h3 : t ≤ t₀ * (1 + c * (t - t₀)) := by nlinarith
  rw [h1]
  have hE : 0 < Real.exp (-(c * t₀)) := Real.exp_pos _
  have h4 : t * Real.exp (-(c * (t - t₀))) ≤ t₀ := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    calc t ≤ t₀ * (1 + c * (t - t₀)) := h3
      _ ≤ t₀ * Real.exp (c * (t - t₀)) := mul_le_mul_of_nonneg_left h2 ht₀0.le
  calc t * (Real.exp (-(c * t₀)) * Real.exp (-(c * (t - t₀))))
      = Real.exp (-(c * t₀)) * (t * Real.exp (-(c * (t - t₀)))) := by ring
    _ ≤ Real.exp (-(c * t₀)) * t₀ := mul_le_mul_of_nonneg_left h4 hE.le
    _ = t₀ * Real.exp (-(c * t₀)) := by ring

theorem log_le_of_le_exp {x c : ℝ} (hx : 0 < x) (h : x ≤ Real.exp c) : Real.log x ≤ c :=
  (Real.log_le_iff_le_exp hx).2 h

theorem log1400_le : Real.log 1400 ≤ 7.2443 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 7 (u := 0.2443) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log_107644_le : Real.log 1.07644e8 ≤ 18.4944 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 18 (u := 0.4944) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log_104344_le : Real.log 1.04344e8 ≤ 18.4633 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 18 (u := 0.4633) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log125_le : Real.log 1.25 ≤ 0.22315 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 0 (u := 0.22315) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log34_le : Real.log (3 / 4) ≤ -0.2876 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := Real.exp_bound' (x := 0.2876) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  norm_num; linarith

theorem neg_log0355_le : -Real.log 0.355 ≤ 1.0357 := by
  rw [← Real.log_inv]
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 1 (u := 0.0357) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log300001_le : Real.log 300001 ≤ 12.62 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 12 (u := 0.62) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log512_le : Real.log 512 ≤ 6.2384 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 6 (u := 0.2384) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log_ratio_23_ge : 1.4696 ≤ Real.log (10 / 2.3) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound' (x := 0.7348) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp 1.4696 = Real.exp 0.7348 * Real.exp 0.7348 := by rw [← Real.exp_add]; norm_num
  rw [e]
  have h0 := Real.exp_pos 0.7348
  nlinarith

theorem log_ratio_3_ge : 1.2039 ≤ Real.log (10 / 3) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound' (x := 0.60195) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp 1.2039 = Real.exp 0.60195 * Real.exp 0.60195 := by rw [← Real.exp_add]; norm_num
  rw [e]
  have h0 := Real.exp_pos 0.60195
  nlinarith

theorem logBP_le {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 300000) :
    Real.log (BP q (1e8 / q + 3.48) / 0.355) ≤ 213.4 := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2' : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hq3' : (q:ℝ) ≤ 300000 := by exact_mod_cast hq3
  rw [Explicit.log_BP_eq]
  have hT : (0:ℝ) ≤ 1e8 / q + 3.48 := by positivity
  rw [abs_of_nonneg hT]
  have e1 : 1e8 / (q:ℝ) + 3.48 + 22 = (1e8 + 25.48 * q) / q := by field_simp; ring
  have e2 : 1.25 * (1e8 / (q:ℝ) + 3.48 + 11) = 1.25 * ((1e8 + 14.48 * q) / q) := by field_simp; ring
  rw [e1, e2, Real.log_div (by positivity) hq0.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_div (by positivity) hq0.ne']
  have h1 : Real.log (q + 1) - 2 * Real.log q ≤ -0.2876 := by
    have e : Real.log (q + 1) - 2 * Real.log q = Real.log ((q + 1) / q ^ 2) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    rw [e]
    have h34 : ((q:ℝ) + 1) / q ^ 2 ≤ 3 / 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    exact (Real.log_le_log (by positivity) h34).trans log34_le
  have h2 : Real.log (1e8 + 25.48 * q) ≤ 18.4944 :=
    (Real.log_le_log (by positivity) (by linarith)).trans log_107644_le
  have h3 : Real.log (1e8 + 14.48 * q) ≤ 18.4633 :=
    (Real.log_le_log (by positivity) (by linarith)).trans log_104344_le
  have := log1400_le
  have := log125_le
  have := neg_log0355_le
  linarith

theorem ZL_le {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 300000) : ZL q (1e8 / q) ≤ 145.21 := by
  unfold ZL
  have h := logBP_le hq2 hq3
  have hl := log_ratio_23_ge
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Explicit.log_BP_pos q (1e8 / q + 3.48)]

theorem Z3_le {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 300000) : Z3 q (1e8 / q) ≤ 177.26 := by
  unfold Z3
  have hm : Real.log (BP q (1e8 / q) / 0.355) ≤ Real.log (BP q (1e8 / q + 3.48) / 0.355) := by
    apply Explicit.log_BP_mono
    have : (0:ℝ) ≤ 1e8 / q := by positivity
    rw [abs_of_nonneg this, abs_of_nonneg (by positivity)]; linarith
  have h := (hm.trans (logBP_le hq2 hq3))
  have hl := log_ratio_3_ge
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Explicit.log_BP_pos q (1e8 / q)]

theorem rhoB_le : rhoB ≤ 0.5406 := by
  unfold rhoB
  have h := exp_split_ge 0 (u := 0.61512) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num; linarith

theorem exp_neg74_le : Real.exp (-74) ≤ 1e-32 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have := exp_nat_ge 74
  norm_num at this ⊢; linarith

theorem log22_le : Real.log 22 ≤ 3.0911 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 3 (u := 0.0911) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log1375_le : Real.log 13.75 ≤ 2.6211 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 2 (u := 0.6211) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem E0b_le {q : ℕ} [NeZero q] (hq3 : q ≤ 300000) : E0b q ≤ 15300 := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq3' : (q:ℝ) ≤ 300000 := by exact_mod_cast hq3
  unfold E0b
  rw [Explicit.log_BP_eq, abs_zero, zero_add, zero_add, show (1.25 : ℝ) * 11 = 13.75 by norm_num]
  have hl1 : Real.log q ≤ 12.62 := (Real.log_le_log hq0 hq3').trans log_3e5_le
  have hl2 : Real.log (q + 1) ≤ 12.62 :=
    (Real.log_le_log (by positivity) (by linarith)).trans log300001_le
  have := log1400_le
  have := log22_le
  have := log1375_le
  have := neg_log0355_le
  have hl := log_ratio_3_ge
  have hS : Real.log 1400 + 9 * Real.log q + Real.log (q + 1) + Real.log 22 + 10 * Real.log 13.75 -
      Real.log 0.355 ≤ 163.79 := by linarith
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith [Explicit.log_BP_pos q 0]

theorem log9201_le : Real.log 9201 ≤ 9.2 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 9 (u := 0.2) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log_1e8p_le : Real.log (1e8 + 25.48) ≤ 18.43 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 18 (u := 0.43) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log_125e8p_le : Real.log (1.25 * (1e8 + 14.48)) ≤ 18.65 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 18 (u := 0.65) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log_BPz2_le : Real.log (BPz2 (1e8 + 3.48) / 0.355) ≤ 200 := by
  have hT : BPz2 (1e8 + 3.48) ≤ 9201 * (1e8 + 25.48) * (1.25 * (1e8 + 14.48)) ^ 9 := by
    unfold BPz2
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1e8 + 3.48)]
    norm_num
  have hpos : (0:ℝ) < 9201 * (1e8 + 25.48) * (1.25 * (1e8 + 14.48)) ^ 9 := by positivity
  have hB0 : 0 < BPz2 (1e8 + 3.48) := by unfold BPz2; positivity
  refine (Real.log_le_log (div_pos hB0 (by norm_num)) (div_le_div_of_nonneg_right hT (by norm_num))).trans ?_
  rw [Real.log_div hpos.ne' (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have := log9201_le
  have := log_1e8p_le
  have := log_125e8p_le
  have := neg_log0355_le
  push_cast
  linarith

theorem log_BPz2_zero_le : Real.log (BPz2 0 / 0.355) ≤ 40 := by
  have hv : BPz2 0 = 9200 * 22 * (1.25 * 11) ^ 9 + 20 * 22 ^ 3 * (1.25 * 11) ^ 2 := by
    unfold BPz2; norm_num
  rw [hv]
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_nat_ge 40
  norm_num at h ⊢; linarith

theorem ZLz_le : ZLg BPz2 1e8 ≤ 136.1 := by
  unfold ZLg
  have h := log_BPz2_le
  have hl := log_ratio_23_ge
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Explicit.polyDatum_zeta2.log_pos (1e8 + 3.48)]

theorem Z3z_le : Z3g BPz2 1e8 ≤ 166.2 := by
  unfold Z3g
  have hm : Real.log (BPz2 1e8 / 0.355) ≤ Real.log (BPz2 (1e8 + 3.48) / 0.355) :=
    Explicit.polyDatum_zeta2.log_mono (by rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num)
  have h := hm.trans log_BPz2_le
  have hl := log_ratio_3_ge
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Explicit.polyDatum_zeta2.log_pos 1e8]

theorem cE0_le : Cg * 300 * (2 * aH) ≤ 38772 := by
  have := cA_le
  have e : Cg * 300 * (2 * aH) = 300 * (Cg * (2 * aH)) := by ring
  rw [e]; linarith

theorem cKv_le : Cg * (300 * Real.exp 1) * (2 * aH) ≤ 1.054e5 := by
  have h1 := cA_le
  have h0 := cA_nonneg
  have he := Real.exp_one_lt_d9
  have e : Cg * (300 * Real.exp 1) * (2 * aH) = 300 * Real.exp 1 * (Cg * (2 * aH)) := by ring
  rw [e]
  have : 300 * Real.exp 1 * (Cg * (2 * aH)) ≤ 300 * 2.7182818286 * 129.24 :=
    mul_le_mul (by linarith) h1 h0 (by norm_num)
  linarith

theorem cKv_nonneg : 0 ≤ Cg * (300 * Real.exp 1) * (2 * aH) := by
  have := Explicit.Cg_nonneg; have := Explicit.aH_pos; positivity

theorem thP_bounds {δ : ℝ} (hδ : |δ| ≤ 6e5) :
    2 / thP δ ≤ 4.2858e6 ∧ 2 / thP δ ^ 2 ≤ 9.1838e12 := by
  have hθ : 0.28 / 600001 ≤ thP δ := by
    unfold thP
    refine le_min ?_ (by norm_num)
    unfold thetaD
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hθ0 : (0:ℝ) < 0.28 / 600001 := by norm_num
  constructor
  · calc 2 / thP δ ≤ 2 / (0.28 / 600001) := div_le_div_of_nonneg_left (by norm_num) hθ0 hθ
      _ ≤ 4.2858e6 := by norm_num
  · calc 2 / thP δ ^ 2 ≤ 2 / (0.28 / 600001) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hθ0.le hθ 2)
      _ ≤ 9.1838e12 := by norm_num

theorem DN_le {q : ℕ} [NeZero q] (hq3 : q ≤ 300000) : DN q ≤ 133.48 := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq3' : (q:ℝ) ≤ 300000 := by exact_mod_cast hq3
  unfold DN
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hl1 : Real.log q ≤ 12.62 := (Real.log_le_log hq0 hq3').trans log_3e5_le
  have hl2 : Real.log (q + 1) ≤ 12.62 :=
    (Real.log_le_log (by positivity) (by linarith)).trans log300001_le
  have := log512_le
  have := neg_log0355_le
  push_cast; linarith

theorem log2_const_le : 2 / Real.log 2 + 4.8 ≤ 7.6855 := by
  have := Real.log_two_gt_d9
  rw [← le_sub_iff_add_le, div_le_iff₀ (by linarith)]; nlinarith

theorem log2_const_nonneg : 0 ≤ 2 / Real.log 2 + 4.8 := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity

theorem VgL_le {D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 133.48) {δ : ℝ} (hδ : |δ| ≤ 6e5) :
    VgL D (Cg * (300 * Real.exp 1) * (2 * aH)) (thP δ) ≤ 2e19 := by
  obtain ⟨h1, h2⟩ := thP_bounds hδ
  have hθ0 := Explicit.thP_pos δ
  unfold VgL
  have hX : (D + 37) * (2 / thP δ) + 2.6 * (2 / thP δ ^ 2) ≤ (133.48 + 37) * 4.2858e6 + 2.6 * 9.1838e12 := by
    gcongr
  have hX0 : 0 ≤ (D + 37) * (2 / thP δ) + 2.6 * (2 / thP δ ^ 2) := by positivity
  have hK := cKv_le
  have hK0 := cKv_nonneg
  have hl := log2_const_le
  have hl0 := log2_const_nonneg
  calc Cg * (300 * Real.exp 1) * (2 * aH) * (2 / Real.log 2 + 4.8) *
        ((D + 37) * (2 / thP δ) + 2.6 * (2 / thP δ ^ 2))
      ≤ 1.054e5 * 7.6855 * ((133.48 + 37) * 4.2858e6 + 2.6 * 9.1838e12) := by gcongr
    _ ≤ 2e19 := by norm_num

/-! ## `E₂`: a generic bound -/

theorem E2_gen_le {B : ℝ → ℝ} {κ T0 δ T1 u0 Z C IA EBb EAb : ℝ}
    (hT1 : 7 ≤ T1) (hT1' : T1 ≤ T0 - 200)
    (hEBb : 0.892 * (T1 * Real.exp (-(0.1598 * T1))) ≤ EBb)
    (hu0 : 10 ≤ u0) (hu : δ ≠ 0 → u0 ≤ (T0 - 200) / (π * |δ|))
    (hEAb : 0.588 * (u0 ^ 2 * Real.exp (-0.1065 * u0 ^ 2)) ≤ EAb)
    (hZ0 : 0 ≤ Z3g B T0) (hZ : Z3g B T0 ≤ Z) (hC0 : 0 ≤ c3g κ T0) (hC : c3g κ T0 ≤ C)
    (hIA : 1 / (1 - rhoA δ) ≤ IA) :
    E2g B κ T0 (Cg * (2 * aH) * EB (T0 - 200)) (Cg * (2 * aH) * EA (T0 - 200) δ) rhoB (rhoA δ) ≤
      129.24 * (EBb * (2 * Z * 2.1768 + 2 * C * 2.1768 ^ 2) + EAb * (2 * Z * IA + 2 * C * IA ^ 2)) := by
  have hEB : EB (T0 - 200) ≤ EBb := by
    unfold EB
    have hm := mul_exp_anti (c := 0.1598) (t₀ := T1) (t := T0 - 200) (by norm_num) (by linarith) hT1'
    rw [show -0.1598 * (T0 - 200) = -(0.1598 * (T0 - 200)) by ring, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hm (by norm_num)).trans hEBb
  have hEB0 := Explicit.EB_nonneg (by linarith : (0:ℝ) ≤ T0 - 200)
  have hEBb0 : 0 ≤ EBb := hEB0.trans hEB
  have hEAb0 : 0 ≤ EAb := le_trans (by positivity) hEAb
  have hEA : EA (T0 - 200) δ ≤ EAb := by
    unfold EA
    split_ifs with hδ0
    · exact hEAb0
    · have hg := Explicit.gauss_sq_anti hu0 (hu hδ0)
      calc 0.588 * ((T0 - 200) / (π * |δ|)) ^ 2 * Real.exp (-0.1065 * ((T0 - 200) / (π * |δ|)) ^ 2)
          = 0.588 * (((T0 - 200) / (π * |δ|)) ^ 2 *
              Real.exp (-0.1065 * ((T0 - 200) / (π * |δ|)) ^ 2)) := by ring
        _ ≤ 0.588 * (u0 ^ 2 * Real.exp (-0.1065 * u0 ^ 2)) := by gcongr
        _ ≤ EAb := hEAb
  have hEA0 := Explicit.EA_nonneg (T0 - 200) δ
  have hB := rhoB_le
  have hB1 : 1 / (1 - rhoB) ≤ 2.1768 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hB0 : 0 ≤ 1 / (1 - rhoB) := by rw [one_div]; exact inv_nonneg.2 (by linarith)
  have hA0 : 0 ≤ 1 / (1 - rhoA δ) := by
    have := Explicit.rhoA_lt_one δ; rw [one_div]; exact inv_nonneg.2 (by linarith)
  have hIA0 : 0 ≤ IA := hA0.trans hIA
  have hZp : 0 ≤ Z := hZ0.trans hZ
  have hCp : 0 ≤ C := hC0.trans hC
  unfold E2g
  rw [div_eq_mul_one_div (2 * Z3g B T0) (1 - rhoB), div_eq_mul_one_div (2 * c3g κ T0) ((1 - rhoB) ^ 2),
    div_eq_mul_one_div (2 * Z3g B T0) (1 - rhoA δ),
    div_eq_mul_one_div (2 * c3g κ T0) ((1 - rhoA δ) ^ 2), ← one_div_pow, ← one_div_pow]
  have hX : 2 * Z3g B T0 * (1 / (1 - rhoB)) + 2 * c3g κ T0 * (1 / (1 - rhoB)) ^ 2 ≤
      2 * Z * 2.1768 + 2 * C * 2.1768 ^ 2 := by
    have h1 : Z3g B T0 * (1 / (1 - rhoB)) ≤ Z * 2.1768 := mul_le_mul hZ hB1 hB0 hZp
    have h2 : c3g κ T0 * (1 / (1 - rhoB)) ^ 2 ≤ C * 2.1768 ^ 2 :=
      mul_le_mul hC (pow_le_pow_left₀ hB0 hB1 2) (by positivity) hCp
    linarith
  have hY : 2 * Z3g B T0 * (1 / (1 - rhoA δ)) + 2 * c3g κ T0 * (1 / (1 - rhoA δ)) ^ 2 ≤
      2 * Z * IA + 2 * C * IA ^ 2 := by
    have h1 : Z3g B T0 * (1 / (1 - rhoA δ)) ≤ Z * IA := mul_le_mul hZ hIA hA0 hZp
    have h2 : c3g κ T0 * (1 / (1 - rhoA δ)) ^ 2 ≤ C * IA ^ 2 :=
      mul_le_mul hC (pow_le_pow_left₀ hA0 hIA 2) (by positivity) hCp
    linarith
  have hX0 : 0 ≤ 2 * Z3g B T0 * (1 / (1 - rhoB)) + 2 * c3g κ T0 * (1 / (1 - rhoB)) ^ 2 := by
    positivity
  have hY0 : 0 ≤ 2 * Z3g B T0 * (1 / (1 - rhoA δ)) + 2 * c3g κ T0 * (1 / (1 - rhoA δ)) ^ 2 := by
    positivity
  have hcA := cA_le
  have hcA0 := cA_nonneg
  have hEB' : Cg * (2 * aH) * EB (T0 - 200) ≤ 129.24 * EBb := mul_le_mul hcA hEB hEB0 (by norm_num)
  have hEA' : Cg * (2 * aH) * EA (T0 - 200) δ ≤ 129.24 * EAb := mul_le_mul hcA hEA hEA0 (by norm_num)
  have h1 := mul_le_mul hEB' hX hX0 (by positivity)
  have h2 := mul_le_mul hEA' hY hY0 (by positivity)
  linarith

/-! ## Exponential bounds -/

theorem exp_neg_3995_le : Real.exp (-(0.1598 * 250)) ≤ 4.47e-18 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have h := exp_split_ge 39 (u := 0.95) (by norm_num) 12
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem exp_neg_4213_le : Real.exp (-0.1065 * (19.89:ℝ) ^ 2) ≤ 5.05e-19 := by
  refine (Real.exp_le_exp.2 (show -0.1065 * (19.89:ℝ) ^ 2 ≤ -(42 + 0.13) by norm_num)).trans ?_
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have h := exp_split_ge 42 (u := 0.13) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem exp_neg57_le : Real.exp (-0.1065 * (23.3:ℝ) ^ 2) ≤ 1.76e-25 := by
  refine (Real.exp_le_exp.2 (show -0.1065 * (23.3:ℝ) ^ 2 ≤ -(57:ℕ) by norm_num)).trans ?_
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have := exp_nat_ge 57
  norm_num at this ⊢; linarith

theorem EBb_small {T1 : ℝ} (h : 74 ≤ 0.1598 * T1) {c : ℝ} (hc : 0.892 * (T1 * 1e-32) ≤ c) :
    0.892 * (T1 * Real.exp (-(0.1598 * T1))) ≤ c := by
  have hT : 0 ≤ T1 := by linarith
  have he : Real.exp (-(0.1598 * T1)) ≤ 1e-32 :=
    (Real.exp_le_exp.2 (by linarith : -(0.1598 * T1) ≤ -74)).trans exp_neg74_le
  exact le_trans (by gcongr) hc

theorem EAb_265 : 0.588 * ((26.5:ℝ) ^ 2 * Real.exp (-0.1065 * (26.5:ℝ) ^ 2)) ≤ 4.13e-30 := by
  have he : Real.exp (-0.1065 * (26.5:ℝ) ^ 2) ≤ 1e-32 :=
    (Real.exp_le_exp.2 (by norm_num)).trans exp_neg74_le
  calc 0.588 * ((26.5:ℝ) ^ 2 * Real.exp (-0.1065 * (26.5:ℝ) ^ 2)) ≤ 0.588 * ((26.5:ℝ) ^ 2 * 1e-32) := by
        gcongr
    _ ≤ 4.13e-30 := by norm_num

theorem EAb_1989 : 0.588 * ((19.89:ℝ) ^ 2 * Real.exp (-0.1065 * (19.89:ℝ) ^ 2)) ≤ 1.2e-16 := by
  calc 0.588 * ((19.89:ℝ) ^ 2 * Real.exp (-0.1065 * (19.89:ℝ) ^ 2)) ≤
        0.588 * ((19.89:ℝ) ^ 2 * 5.05e-19) := by gcongr; exact exp_neg_4213_le
    _ ≤ 1.2e-16 := by norm_num

theorem EAb_233 : 0.588 * ((23.3:ℝ) ^ 2 * Real.exp (-0.1065 * (23.3:ℝ) ^ 2)) ≤ 6e-23 := by
  calc 0.588 * ((23.3:ℝ) ^ 2 * Real.exp (-0.1065 * (23.3:ℝ) ^ 2)) ≤
        0.588 * ((23.3:ℝ) ^ 2 * 1.76e-25) := by gcongr; exact exp_neg57_le
    _ ≤ 6e-23 := by norm_num

theorem IA_le {δ D IA : ℝ} (hδ : |δ| ≤ D) (h : 1 + 3.1416 * (D + 1) / (1.93 * 4.4) ≤ IA) :
    1 / (1 - rhoA δ) ≤ IA := by
  have hpi := Real.pi_lt_d4
  unfold rhoA
  refine (Explicit.inv_one_sub_exp_neg_le (by positivity)).trans ?_
  rw [one_div_div]
  have : π * (|δ| + 1) / (1.93 * 4.4) ≤ 3.1416 * (D + 1) / (1.93 * 4.4) :=
    div_le_div_of_nonneg_right (mul_le_mul hpi.le (by linarith) (by positivity)
      (by linarith [abs_nonneg δ])) (by norm_num)
  linarith

theorem c3g_le {κ T0 Tm C : ℝ} (hκ : 0 ≤ κ) (hTm : 0 < Tm) (hT : Tm ≤ T0)
    (h : κ * 4.4 ≤ C * (Tm * 1.2039)) : c3g κ T0 ≤ C := by
  unfold c3g
  have hl := log_ratio_3_ge
  have hT0 : 0 < T0 := lt_of_lt_of_le hTm hT
  rw [div_div, div_le_iff₀ (mul_pos hT0 (by linarith))]
  have hC : 0 ≤ C := by
    by_contra hC; push Not at hC
    have : C * (Tm * 1.2039) < 0 := mul_neg_of_neg_of_pos hC (by positivity)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hT hC, mul_le_mul_of_nonneg_left hl (mul_nonneg hC hT0.le)]

theorem c3g_nonneg {κ T0 : ℝ} (hκ : 0 ≤ κ) (hT0 : 0 < T0) : 0 ≤ c3g κ T0 :=
  div_nonneg (by positivity) (Explicit.log_ratio_pos (by norm_num) (by norm_num)).le

theorem u_le {δ D u0 T0 q : ℝ} (_hq : 0 < q) (hδ : |δ| ≤ D / q) (hu0 : 0 ≤ u0)
    (h : u0 * (3.1416 * (D / q)) ≤ T0 - 200) : δ ≠ 0 → u0 ≤ (T0 - 200) / (π * |δ|) := by
  intro hδ0
  have hpi := Real.pi_lt_d4
  have hd : 0 < |δ| := abs_pos.2 hδ0
  rw [le_div_iff₀ (by positivity)]
  have h1 : π * |δ| ≤ 3.1416 * (D / q) := mul_le_mul hpi.le hδ (abs_nonneg _) (by norm_num)
  exact (mul_le_mul_of_nonneg_left h1 hu0).trans h

/-! ## `E₁` -/

theorem E1P_le {q : ℕ} [NeZero q] {T0 Cq Z S1 S2 : ℝ} (hT0 : 0 ≤ T0) (hA : T0 + 3.48 ≤ Cq / q)
    (hZ : ZL q T0 ≤ Z) (hS1 : 2 * 3.1416 * 0.6403 * (2 * Cq) ≤ S1 ^ 2)
    (hS2 : 2 * 3.1416 * 1.129 * (2 * Cq) ≤ S2 ^ 2) (hS1p : 0 ≤ S1) (hS2p : 0 ≤ S2) :
    E1g (BP q) T0 (2 * π * 0.6403) (2 * π * 1.129) ≤ Z * (S1 / 3.48 + S2) / √q := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hs0 : 0 < √(q:ℝ) := Real.sqrt_pos.2 hq0
  set A := (Jl T0 : ℝ) * 3.48 with hAdef
  have hA1 : A ≤ T0 + 3.48 := by
    rw [hAdef]; unfold Jl; push_cast
    have := Nat.floor_le (show (0:ℝ) ≤ T0 / 3.48 by positivity)
    rw [le_div_iff₀ (by norm_num)] at this
    linarith
  have hA2 : A ≤ Cq / q := hA1.trans hA
  have hA0 : 0 ≤ A := by positivity
  have hCq : 0 ≤ Cq := by
    have := hA0.trans hA2
    rwa [le_div_iff₀ hq0, zero_mul] at this
  have hpi := Real.pi_lt_d4
  have hsq : ∀ c K : ℝ, 0 ≤ c → 0 ≤ K → 2 * 3.1416 * c * (2 * Cq) ≤ K ^ 2 →
      √(2 * π * c * (2 * A)) ≤ K / √q := by
    intro c K hc hK h
    have h1 : 2 * π * c * (2 * A) ≤ K ^ 2 / q := by
      calc 2 * π * c * (2 * A) ≤ 2 * 3.1416 * c * (2 * (Cq / q)) := by gcongr
        _ = (2 * 3.1416 * c * (2 * Cq)) / q := by ring
        _ ≤ K ^ 2 / q := div_le_div_of_nonneg_right h hq0.le
    calc √(2 * π * c * (2 * A)) ≤ √(K ^ 2 / q) := Real.sqrt_le_sqrt h1
      _ = K / √q := by rw [Real.sqrt_div' _ hq0.le, Real.sqrt_sq hK]
  have h1 := hsq 0.6403 S1 (by norm_num) hS1p hS1
  have h2 := hsq 1.129 S2 (by norm_num) hS2p hS2
  have hZ0 := Explicit.ZL_nonneg q T0
  show ZL q T0 * ((1 / 3.48) * √(2 * π * 0.6403 * (2 * A)) + √(2 * π * 1.129 * (2 * A))) ≤ _
  have hX : (1 / 3.48) * √(2 * π * 0.6403 * (2 * A)) + √(2 * π * 1.129 * (2 * A)) ≤
      (S1 / 3.48 + S2) / √q := by
    have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 1 / 3.48)
    have e : (1 / 3.48) * (S1 / √q) + S2 / √q = (S1 / 3.48 + S2) / √q := by field_simp
    linarith
  have hX0 : 0 ≤ (1 / 3.48) * √(2 * π * 0.6403 * (2 * A)) + √(2 * π * 1.129 * (2 * A)) := by positivity
  calc ZL q T0 * ((1 / 3.48) * √(2 * π * 0.6403 * (2 * A)) + √(2 * π * 1.129 * (2 * A)))
      ≤ Z * ((S1 / 3.48 + S2) / √q) := mul_le_mul hZ hX hX0 (hZ0.trans hZ)
    _ = Z * (S1 / 3.48 + S2) / √q := by ring

theorem log825_le : Real.log 825.48 ≤ 6.7162 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 6 (u := 0.7162) (by norm_num) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem log1018_le : Real.log 1018.1 ≤ 6.926 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 6 (u := 0.926) (by norm_num) 12
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith

theorem logBP_R3_le {q : ℕ} [NeZero q] (hq3 : q ≤ 300000) {T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 803.48) :
    Real.log (BP q T / 0.355) ≤ 210.46 := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq3' : (q:ℝ) ≤ 300000 := by exact_mod_cast hq3
  rw [Explicit.log_BP_eq, abs_of_nonneg hT0]
  have hl1 : Real.log q ≤ 12.62 := (Real.log_le_log hq0 hq3').trans log_3e5_le
  have hl2 : Real.log (q + 1) ≤ 12.62 :=
    (Real.log_le_log (by positivity) (by linarith)).trans log300001_le
  have h3 : Real.log (T + 22) ≤ 6.7162 :=
    (Real.log_le_log (by positivity) (by linarith)).trans log825_le
  have h4 : Real.log (1.25 * (T + 11)) ≤ 6.926 :=
    (Real.log_le_log (by positivity) (by linarith)).trans log1018_le
  have := log1400_le
  have := neg_log0355_le
  linarith

theorem ZL_R3_le {q : ℕ} [NeZero q] (hq1 : 125000 < q) (hq3 : q ≤ 300000) :
    ZL q (200 + 7.5e7 / q) ≤ 143.21 := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1' : (125000:ℝ) < q := by exact_mod_cast hq1
  have hT : 7.5e7 / (q:ℝ) ≤ 600 := by rw [div_le_iff₀ hq0]; linarith
  unfold ZL
  have h := logBP_R3_le hq3 (T := 200 + 7.5e7 / q + 3.48) (by positivity) (by linarith)
  have hl := log_ratio_23_ge
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Explicit.log_BP_pos q (200 + 7.5e7 / q + 3.48)]

theorem Z3_R3_le {q : ℕ} [NeZero q] (hq1 : 125000 < q) (hq3 : q ≤ 300000) :
    Z3 q (200 + 7.5e7 / q) ≤ 174.82 := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1' : (125000:ℝ) < q := by exact_mod_cast hq1
  have hT : 7.5e7 / (q:ℝ) ≤ 600 := by rw [div_le_iff₀ hq0]; linarith
  unfold Z3
  have h := logBP_R3_le hq3 (T := 200 + 7.5e7 / q) (by positivity) (by linarith)
  have hl := log_ratio_3_ge
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Explicit.log_BP_pos q (200 + 7.5e7 / q)]

/-! ## `E₂` in the four ranges -/

theorem E2_R1 {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hq : q ≤ 150000) {δ : ℝ} (hδ : |δ| ≤ 600000 / q) :
    E2g (BP q) 11 (1e8 / q) (Cg * (2 * aH) * EB (1e8 / q - 200))
      (Cg * (2 * aH) * EA (1e8 / q - 200) δ) rhoB (rhoA δ) ≤ 1e-18 := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2' : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hq' : (q:ℝ) ≤ 150000 := by exact_mod_cast hq
  have hT : (666.66:ℝ) ≤ 1e8 / q := by rw [le_div_iff₀ hq0]; nlinarith
  have hD : |δ| ≤ 300000 := hδ.trans (by rw [div_le_iff₀ hq0]; nlinarith)
  refine (E2_gen_le (T1 := 466) (u0 := 26.5) (Z := 177.26) (C := 0.0604) (IA := 1.11e5) (EBb := 5e-30)
    (EAb := 4.13e-30) (by norm_num) (by linarith) (EBb_small (by norm_num) (by norm_num)) (by norm_num)
    (u_le hq0 hδ (by norm_num) ?_) EAb_265 (Explicit.Z3_nonneg q _) (Z3_le hq2 (by omega))
    (c3g_nonneg (by norm_num) (by linarith)) (c3g_le (by norm_num) (by norm_num) hT (by norm_num))
    (IA_le hD (by norm_num))).trans (by norm_num)
  rw [show (26.5 : ℝ) * (3.1416 * (600000 / q)) = (26.5 * 3.1416 * 600000) / q by ring,
    show (1e8 : ℝ) / q - 200 = (1e8 - 200 * q) / q by field_simp]
  exact div_le_div_of_nonneg_right (by nlinarith) hq0.le

theorem E2_R2s {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hq : q ≤ 60000) {δ : ℝ} (hδ : |δ| ≤ 1200000 / q) :
    E2g (BP q) 11 (1e8 / q) (Cg * (2 * aH) * EB (1e8 / q - 200))
      (Cg * (2 * aH) * EA (1e8 / q - 200) δ) rhoB (rhoA δ) ≤ 2e-11 := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2' : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hq' : (q:ℝ) ≤ 60000 := by exact_mod_cast hq
  have hT : (1666.66:ℝ) ≤ 1e8 / q := by rw [le_div_iff₀ hq0]; nlinarith
  have hD : |δ| ≤ 600000 := hδ.trans (by rw [div_le_iff₀ hq0]; nlinarith)
  refine (E2_gen_le (T1 := 600) (u0 := 23.3) (Z := 177.26) (C := 0.0242) (IA := 2.22e5) (EBb := 6e-30)
    (EAb := 6e-23) (by norm_num) (by linarith) (EBb_small (by norm_num) (by norm_num)) (by norm_num)
    (u_le hq0 hδ (by norm_num) ?_) EAb_233 (Explicit.Z3_nonneg q _) (Z3_le hq2 (by omega))
    (c3g_nonneg (by norm_num) (by linarith)) (c3g_le (by norm_num) (by norm_num) hT (by norm_num))
    (IA_le hD (by norm_num))).trans (by norm_num)
  rw [show (23.3 : ℝ) * (3.1416 * (1200000 / q)) = (23.3 * 3.1416 * 1200000) / q by ring,
    show (1e8 : ℝ) / q - 200 = (1e8 - 200 * q) / q by field_simp]
  exact div_le_div_of_nonneg_right (by nlinarith) hq0.le

theorem E2_R2m {q : ℕ} [NeZero q] (hq1 : 60000 ≤ q) (hq : q ≤ 125000) {δ : ℝ}
    (hδ : |δ| ≤ 1200000 / q) :
    E2g (BP q) 11 (1e8 / q) (Cg * (2 * aH) * EB (1e8 / q - 200))
      (Cg * (2 * aH) * EA (1e8 / q - 200) δ) rhoB (rhoA δ) ≤ 4.84e-11 := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1' : (60000:ℝ) ≤ q := by exact_mod_cast hq1
  have hq' : (q:ℝ) ≤ 125000 := by exact_mod_cast hq
  have hT : (800:ℝ) ≤ 1e8 / q := by rw [le_div_iff₀ hq0]; nlinarith
  have hD : |δ| ≤ 20 := hδ.trans (by rw [div_le_iff₀ hq0]; nlinarith)
  refine (E2_gen_le (T1 := 600) (u0 := 19.89) (Z := 177.26) (C := 0.0503) (IA := 8.77) (EBb := 6e-30)
    (EAb := 1.2e-16) (by norm_num) (by linarith) (EBb_small (by norm_num) (by norm_num)) (by norm_num)
    (u_le hq0 hδ (by norm_num) ?_) EAb_1989 (Explicit.Z3_nonneg q _) (Z3_le (by omega) (by omega))
    (c3g_nonneg (by norm_num) (by linarith)) (c3g_le (by norm_num) (by norm_num) hT (by norm_num))
    (IA_le hD (by norm_num))).trans (by norm_num)
  rw [show (19.89 : ℝ) * (3.1416 * (1200000 / q)) = (19.89 * 3.1416 * 1200000) / q by ring,
    show (1e8 : ℝ) / q - 200 = (1e8 - 200 * q) / q by field_simp]
  exact div_le_div_of_nonneg_right (by nlinarith) hq0.le

theorem E2_R3 {q : ℕ} [NeZero q] (hq1 : 125000 < q) (hq : q ≤ 300000) {δ : ℝ}
    (hδ : |δ| ≤ 1200000 / q) :
    E2g (BP q) 11 (200 + 7.5e7 / q) (Cg * (2 * aH) * EB (200 + 7.5e7 / q - 200))
      (Cg * (2 * aH) * EA (200 + 7.5e7 / q - 200) δ) rhoB (rhoA δ) ≤ 1.2524e-10 := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1' : (125000:ℝ) < q := by exact_mod_cast hq1
  have hq' : (q:ℝ) ≤ 300000 := by exact_mod_cast hq
  have hT250 : (250:ℝ) ≤ 7.5e7 / q := by rw [le_div_iff₀ hq0]; nlinarith
  have hT : (450:ℝ) ≤ 200 + 7.5e7 / q := by linarith
  have hD : |δ| ≤ 9.6 := hδ.trans (by rw [div_le_iff₀ hq0]; nlinarith)
  have hEB : 0.892 * ((250:ℝ) * Real.exp (-(0.1598 * 250))) ≤ 1e-15 := by
    have := exp_neg_3995_le
    nlinarith
  refine (E2_gen_le (T1 := 250) (u0 := 19.89) (Z := 174.82) (C := 0.0894) (IA := 4.922) (EBb := 1e-15)
    (EAb := 1.2e-16) (by norm_num) (by linarith) hEB (by norm_num)
    (u_le hq0 hδ (by norm_num) ?_) EAb_1989 (Explicit.Z3_nonneg q _) (Z3_R3_le hq1 hq)
    (c3g_nonneg (by norm_num) (by linarith)) (c3g_le (by norm_num) (by norm_num) hT (by norm_num))
    (IA_le hD (by norm_num))).trans (by norm_num)
  rw [show (19.89 : ℝ) * (3.1416 * (1200000 / q)) = (19.89 * 3.1416 * 1200000) / q by ring,
    show (200 + 7.5e7 / q - 200 : ℝ) = 7.5e7 / q by ring]
  exact div_le_div_of_nonneg_right (by norm_num) hq0.le

/-! ## The errors -/

theorem sqrt_x_ge' {x : ℝ} (hx : 4.9e26 ≤ x) : 2.2135e13 ≤ √x :=
  Real.le_sqrt_of_sq_le (by nlinarith)

theorem combine_err {s y a b c d K : ℝ} (hs : 0 < s) (hy : 0 < y) (ha : a ≤ 1e-17 / s) (hb : b ≤ K / s)
    (hK : K ≤ 7.66e6) (hc : c ≤ 6.9e-8 / s) (hd : d ≤ 1e-17 / s) :
    a + b / y + c + d ≤ (7.5e-8 + 7.7e6 / y) / s := by
  have hb' : b / y ≤ K / s / y := div_le_div_of_nonneg_right hb hy.le
  have h1 : K / s / y ≤ 7.7e6 / y / s := by
    rw [div_div, div_div, mul_comm s y]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2 : 1e-17 / s + 6.9e-8 / s + 1e-17 / s ≤ 7.5e-8 / s := by
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hs.le
  rw [add_div]
  linarith

theorem errP_le_of {x : ℝ} (hx : 4.9e26 ≤ x) {q : ℕ} [NeZero q] (hq3 : q ≤ 300000) {T0 δ K E2b : ℝ}
    (hδ : |δ| ≤ 6e5)
    (hE1 : E1g (BP q) T0 (2 * π * 0.6403) (2 * π * 1.129) ≤ K / √q) (hK : K ≤ 7.66e6)
    (hE2 : E2g (BP q) 11 T0 (Cg * (2 * aH) * EB (T0 - 200)) (Cg * (2 * aH) * EA (T0 - 200) δ) rhoB
      (rhoA δ) ≤ E2b) (hE2b : E2b * 547.73 ≤ 6.9e-8) :
    errP q T0 δ x ≤ (7.5e-8 + 7.7e6 / √x) / √q := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq3' : (q:ℝ) ≤ 300000 := by exact_mod_cast hq3
  have hs : 0 < √(q:ℝ) := Real.sqrt_pos.2 hq0
  have hsq : √(q:ℝ) ≤ 547.73 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hx0 : 0 < x := by linarith
  have hsx := sqrt_x_ge' hx
  have hinv : ∀ c : ℝ, 0 ≤ c → c / 547.73 ≤ c / √q := fun c hc =>
    div_le_div_of_nonneg_left hc hs hsq
  -- `E₀`
  have hZ : Z3g (BP q) 0 ≤ 136.61 := by
    have h := E0b_le (q := q) hq3
    unfold Explicit.E0b at h
    unfold Z3g
    linarith
  have hZ0 : 0 ≤ Z3g (BP q) 0 := Explicit.Z3_nonneg q 0
  have ha : Cg * 300 * (2 * aH) * Z3g (BP q) 0 / x ≤ 1e-17 / √q := by
    refine le_trans ?_ (hinv _ (by norm_num))
    have hc := cE0_le
    have hc0 : 0 ≤ Cg * 300 * (2 * aH) := by have := cA_nonneg; nlinarith
    have h1 : Cg * 300 * (2 * aH) * Z3g (BP q) 0 ≤ 38772 * 136.61 := mul_le_mul hc hZ hZ0 (by norm_num)
    rw [div_le_iff₀ hx0]
    have : 1e-17 / 547.73 * 4.9e26 ≤ 1e-17 / 547.73 * x := mul_le_mul_of_nonneg_left hx (by norm_num)
    have : (38772 * 136.61 : ℝ) ≤ 1e-17 / 547.73 * 4.9e26 := by norm_num
    linarith
  -- the vertical line
  have hV := VgL_le (DN_nonneg_local q) (DN_le hq3) hδ
  have hV0 : 0 ≤ VgL (DN q) (Cg * (300 * Real.exp 1) * (2 * aH)) (thP δ) := by
    unfold VgL
    have := cKv_nonneg; have := log2_const_nonneg; have := DN_nonneg_local q
    have := Explicit.thP_pos δ
    positivity
  have hd : VgL (DN q) (Cg * (300 * Real.exp 1) * (2 * aH)) (thP δ) / (2 * π * (x * √x)) ≤
      1e-17 / √q := by
    refine le_trans ?_ (hinv _ (by norm_num))
    have hpi := Real.pi_gt_three
    have hxx : 1e26 * 2e13 ≤ x * √x := mul_le_mul (by linarith) (by linarith) (by norm_num) hx0.le
    rw [div_le_iff₀ (by positivity)]
    have : 1e-17 / 547.73 * (2 * 3 * (1e26 * 2e13)) ≤ 1e-17 / 547.73 * (2 * π * (x * √x)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); nlinarith
    have : (2e19 : ℝ) ≤ 1e-17 / 547.73 * (2 * 3 * (1e26 * 2e13)) := by norm_num
    linarith
  have hc : E2g (BP q) 11 T0 (Cg * (2 * aH) * EB (T0 - 200)) (Cg * (2 * aH) * EA (T0 - 200) δ) rhoB
      (rhoA δ) ≤ 6.9e-8 / √q := by
    refine hE2.trans (le_trans ?_ (hinv _ (by norm_num)))
    rw [le_div_iff₀ (by norm_num)]; exact hE2b
  unfold errP
  exact combine_err hs (by linarith) ha hE1 hK hc hd

theorem errPZ_le {x : ℝ} (hx : 4.9e26 ≤ x) {δ : ℝ} (hδ : |δ| ≤ 6e5) :
    errPZ 1e8 δ x ≤ 1e-18 + 6.24e6 / √x := by
  have hx0 : 0 < x := by linarith
  have hsx := sqrt_x_ge' hx
  -- `E₁`
  have hE1 : E1g BPz2 1e8 (2 * π * 0.6403) (2 * π * 1.129) ≤ 6.24e6 := by
    set A := (Jl 1e8 : ℝ) * 3.48 with hA
    have hA1 : A ≤ 1e8 + 3.48 := by
      rw [hA]; unfold Jl; push_cast
      have := Nat.floor_le (show (0:ℝ) ≤ 1e8 / 3.48 by positivity)
      rw [le_div_iff₀ (by norm_num)] at this
      linarith
    have hA0 : 0 ≤ A := by positivity
    have hpi := Real.pi_lt_d4
    have h1 : √(2 * π * 0.6403 * (2 * A)) ≤ 28367 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_pos]
    have h2 : √(2 * π * 1.129 * (2 * A)) ≤ 37667 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_pos]
    have hZ := ZLz_le
    have hZ0 : 0 ≤ ZLg BPz2 1e8 :=
      div_nonneg (Explicit.polyDatum_zeta2.log_pos _).le
        (Explicit.log_ratio_pos (by norm_num) (by norm_num)).le
    unfold E1g
    rw [← hA]
    have hX : (1 / 3.48) * √(2 * π * 0.6403 * (2 * A)) + √(2 * π * 1.129 * (2 * A)) ≤ 45818.5 := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 1 / 3.48)
      norm_num at this ⊢; linarith
    have hX0 : 0 ≤ (1 / 3.48) * √(2 * π * 0.6403 * (2 * A)) + √(2 * π * 1.129 * (2 * A)) := by
      positivity
    calc ZLg BPz2 1e8 * ((1 / 3.48) * √(2 * π * 0.6403 * (2 * A)) + √(2 * π * 1.129 * (2 * A)))
        ≤ 136.1 * 45818.5 := mul_le_mul hZ hX hX0 (by norm_num)
      _ ≤ 6.24e6 := by norm_num
  -- `E₂`
  have hD : |δ| ≤ 6e5 / (1:ℝ) := by simpa using hδ
  have hZ0 : 0 ≤ Z3g BPz2 1e8 :=
    div_nonneg (Explicit.polyDatum_zeta2.log_pos _).le (Explicit.log_ratio_pos (by norm_num) (by norm_num)).le
  have hE2 : E2g BPz2 10 1e8 (Cg * (2 * aH) * EB (1e8 - 200)) (Cg * (2 * aH) * EA (1e8 - 200) δ) rhoB
      (rhoA δ) ≤ 1e-19 := by
    refine (E2_gen_le (T1 := 1000) (u0 := 26.5) (Z := 166.2) (C := 3.66e-7) (IA := 2.22e5) (EBb := 9e-30)
      (EAb := 4.13e-30) (by norm_num) (by norm_num) (EBb_small (by norm_num) (by norm_num)) (by norm_num)
      (u_le one_pos hD (by norm_num) (by norm_num)) EAb_265 hZ0 Z3z_le
      (c3g_nonneg (by norm_num) (by norm_num)) (c3g_le (by norm_num) (by norm_num) le_rfl (by norm_num))
      (IA_le hδ (by norm_num))).trans (by norm_num)
  -- `E₀`, `V`
  have hZ : Z3g BPz2 0 ≤ 33.23 := by
    unfold Z3g
    have h := log_BPz2_zero_le
    have hl := log_ratio_3_ge
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Explicit.polyDatum_zeta2.log_pos 0]
  have hZ00 : 0 ≤ Z3g BPz2 0 :=
    div_nonneg (Explicit.polyDatum_zeta2.log_pos _).le (Explicit.log_ratio_pos (by norm_num) (by norm_num)).le
  have ha : Cg * 300 * (2 * aH) * Z3g BPz2 0 / x ≤ 1e-20 := by
    have hc := cE0_le
    have hc0 : 0 ≤ Cg * 300 * (2 * aH) := by have := cA_nonneg; nlinarith
    have h1 : Cg * 300 * (2 * aH) * Z3g BPz2 0 ≤ 38772 * 33.23 := mul_le_mul hc hZ hZ00 (by norm_num)
    rw [div_le_iff₀ hx0]
    nlinarith
  have hV := VgL_le (D := 3) (by norm_num) (by norm_num) hδ
  have hd : VgL 3 (Cg * (300 * Real.exp 1) * (2 * aH)) (thP δ) / (2 * π * (x * √x)) ≤ 1e-20 := by
    have hpi := Real.pi_gt_three
    have hxx : 1e26 * 2e13 ≤ x * √x := mul_le_mul (by linarith) (by linarith) (by norm_num) hx0.le
    rw [div_le_iff₀ (by positivity)]
    have : 1e-20 * (2 * 3 * (1e26 * 2e13)) ≤ 1e-20 * (2 * π * (x * √x)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); nlinarith
    have : (2e19 : ℝ) ≤ 1e-20 * (2 * 3 * (1e26 * 2e13)) := by norm_num
    linarith
  have hb : E1g BPz2 1e8 (2 * π * 0.6403) (2 * π * 1.129) / √x ≤ 6.24e6 / √x :=
    div_le_div_of_nonneg_right hE1 (Real.sqrt_nonneg _)
  unfold errPZ
  linarith

/-! ## [H, Thm 7.1.4] -/

theorem hT0_of {q δ D T0 : ℝ} (_hq : 0 < q) (hδ : |δ| ≤ D / q) (h1 : 10 * 3.1416 * D / q ≤ T0 - 200)
    (h2 : 250 ≤ T0) : 200 + max (10 * π * |δ|) 50 ≤ T0 := by
  have hpi := Real.pi_lt_d4
  have : 10 * π * |δ| ≤ 10 * 3.1416 * (D / q) :=
    mul_le_mul (by linarith) hδ (abs_nonneg _) (by norm_num)
  have e : 10 * 3.1416 * (D / q) = 10 * 3.1416 * D / q := by ring
  have := max_le (show 10 * π * |δ| ≤ T0 - 200 by linarith) (show (50:ℝ) ≤ T0 - 200 by linarith)
  linarith


end TernaryGoldbach.MajorArcs


