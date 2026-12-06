-- Prove2me | Definitions.hex_60.hex_22.Def_SscCoverGrowth
-- name    : SscCoverGrowth
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:34:34.869027+00:00
-- url     : https://prove2.me/theorems/6022ce1c-7404-54ed-85b9-3ee73b37eedf
-- title:
--   Elementary growth and rounding estimates
-- statement:
--   Control the integer square root, binary logarithm and quarter-power grouping parameters uniformly in the universe size.

import Definitions.hex_9e.hex_a0.Def_SscCoverParameters
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Ssc.CoverGrowth

open CoverParameters
noncomputable abbrev L (n : ℕ) := Real.logb 2 (n:ℝ)
noncomputable abbrev H (n : ℕ) := Real.sqrt (L n)

theorem logLinear {x : ℝ} (pos : 0<x) : Real.logb 2 x≤2*x := by
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
  have := Real.log_le_sub_one_of_pos pos
  nlinarith [mul_nonneg pos.le (show 0≤Real.log 2-1/2 by linarith [Real.log_two_gt_d9])]

theorem threshold : ∃n0 : ℕ, 2≤n0 ∧ ∀n≥n0,4096≤H n := by
  obtain ⟨a,ha⟩ := exists_nat_ge ((2:ℝ)^((4096:ℝ)^2))
  refine ⟨max 2 a,le_max_left ..,?_⟩
  intro n hn
  have two : 2≤n := (le_max_left ..).trans hn
  have cap : (a:ℝ)≤n := by exact_mod_cast (le_max_right ..).trans hn
  have pos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have level : (4096:ℝ)^2≤L n := (Real.le_logb_iff_rpow_le (by norm_num) pos).2 (ha.trans cap)
  exact (Real.le_sqrt (by norm_num) (by linarith : 0≤L n)).2 level

theorem logNonneg {n : ℕ} (hn : 2≤n) : 0≤L n :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1≤n))

theorem precision {n : ℕ} (hn : 2≤n) : L n≤(CoverGuess.precision n:ℝ) ∧ (CoverGuess.precision n:ℝ)≤L n+2 := by
  have pos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have inc : (n:ℝ)≤((n+1:ℕ):ℝ) := by push_cast; linarith
  have dbl : ((n+1:ℕ):ℝ)≤2*n := by exact_mod_cast (by omega : n+1≤2*n)
  have nn : 0≤Real.logb 2 ((n+1:ℕ):ℝ) := Real.logb_nonneg (by norm_num) (by push_cast; linarith)
  change _≤(Nat.clog 2 (n+1):ℝ) ∧ (Nat.clog 2 (n+1):ℝ)≤_
  rw [←Real.natCeil_logb_natCast]
  refine ⟨(Real.logb_le_logb_of_le (by norm_num) pos inc).trans (Nat.le_ceil _),?_⟩
  have logD := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (pos.trans_le inc) dbl
  rw [Real.logb_mul (by norm_num) pos.ne',Real.logb_self_eq_one (by norm_num)] at logD
  exact (Nat.ceil_lt_add_one nn).le.trans (by dsimp only [L]; linarith)

theorem splitterBounds {n : ℕ} (hn : 2≤n) (h : 4≤H n) : H n≤(splitter n:ℝ) ∧ (splitter n:ℝ)≤H n+3 := by
  let p := CoverGuess.precision n
  obtain ⟨low,high⟩ := precision hn
  have up : (p:ℝ)≤((p.sqrt:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' p).le
  have down : (p.sqrt:ℝ)^2≤(p:ℝ) := by exact_mod_cast Nat.sqrt_le' p
  have H2 : H n^2=L n := Real.sq_sqrt (logNonneg hn)
  change H n≤((p.sqrt+1:ℕ):ℝ) ∧ ((p.sqrt+1:ℕ):ℝ)≤H n+3
  push_cast
  constructor
  · exact (Real.sqrt_le_iff).2 ⟨by positivity,low.trans up⟩
  · change (p:ℝ)≤L n+2 at high
    nlinarith [Real.sqrt_nonneg (L n),sq_nonneg ((p.sqrt:ℝ)-(H n+2))]

theorem groupPowers (n : ℕ) : (groups n)^4≤2*(n+1) ∧ n+1≤16*(groups n)^4 := by
  let p := CoverGuess.precision n
  change (2^(p/4))^4≤2*(n+1) ∧ n+1≤16*(2^(p/4))^4
  rw [←pow_mul]
  constructor
  · exact (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.div_mul_le_self p 4)).trans
      (by simpa [p,CoverGuess.precision,two_mul] using D1.ModulusParameters.population n)
  · have h := (Nat.le_pow_clog (by decide : 1<2) (n+1)).trans (Nat.pow_le_pow_right (by decide : 1≤2) (show p≤(p/4)*4+4 by omega))
    rw [pow_add] at h
    simpa only [Nat.mul_comm,show (2:ℕ)^4=16 by decide] using h

theorem room {n : ℕ} (hn : 2≤n) (huge : 4096≤H n) : (2:ℝ)^(300*H n)≤(groups n:ℝ) := by
  have P := (precision hn).1
  have H2 : H n^2=L n := Real.sq_sqrt (logNonneg hn)
  have rel : CoverGuess.precision n≤(CoverGuess.precision n/4)*4+3 := by omega
  have r : (CoverGuess.precision n:ℝ)≤((CoverGuess.precision n/4:ℕ):ℝ)*4+3 := by exact_mod_cast rel
  have bound : 300*H n≤((CoverGuess.precision n/4:ℕ):ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr huge) (show 0≤H n by linarith)]
  change _≤((2^(CoverGuess.precision n/4):ℕ):ℝ)
  push_cast
  rw [←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) bound

theorem groupBounds {n : ℕ} (hn : 2≤n) (huge : 4096≤H n) :
    4≤groups n ∧ (groups n)^2≤n ∧ n≤(groups n)^9 := by
  let z := groups n
  have z4 : 4≤z := by
    have h := (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ)) (by linarith : 2≤300*H n)).trans (room hn huge)
    exact_mod_cast (by simpa only [Real.rpow_two,show (2:ℝ)^2=4 by norm_num] using h : (4:ℝ)≤z)
  obtain ⟨a,b⟩ := groupPowers n
  change z^4≤2*(n+1) at a
  change n+1≤16*z^4 at b
  have square : 4≤z^2 := (by decide : 4≤4^2).trans (Nat.pow_le_pow_left z4 2)
  have cost := Nat.mul_le_mul_right (z^2) square
  have z9 : 16*z^4≤z^9 := by
    have grow : 16≤z^5 := (by decide : 16≤4^5).trans (Nat.pow_le_pow_left z4 5)
    exact (Nat.mul_le_mul_right _ grow).trans_eq (pow_add z 5 4).symm
  exact ⟨z4,by nlinarith [show z^2*z^2=z^4 by ring],(Nat.le_succ n).trans (b.trans z9)⟩

end Ssc.CoverGrowth


