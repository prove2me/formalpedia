-- Prove2me | Definitions.hex_6e.hex_5d.Def_SscVisitDepth
-- name    : SscVisitDepth
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:29:03.750479+00:00
-- url     : https://prove2.me/theorems/6e5de251-a6d9-5177-b809-a5cc2c213ecd
-- title:
--   Depth and degree of the work estimate
-- statement:
--   Bound the number of recursion levels and normalize their transition estimates to the original scale.

import Definitions.hex_59.hex_ce.Def_SscVisitCharges
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Ssc.D1.VisitCharges

theorem realLog {s : ℕ} (hs : 2≤s) : 1≤Real.logb 2 (s:ℝ) ∧ Real.logb 2 (s:ℝ)≤(Nat.clog 2 s:ℝ) := by
  have two : (2:ℝ)≤(s:ℝ) := by exact_mod_cast hs
  have h : (s:ℝ)≤(2:ℝ)^(Nat.clog 2 s) := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) s
  have la := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2) two
  have lb := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith : 0<(s:ℝ)) h
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] using And.intro la lb

noncomputable def series : ℝ := 1+∑' h : ℕ,1/((h:ℝ)+1)^2
noncomputable def coefficient (C : ℕ) : ℝ := series*16*(Real.sqrt (2*(taperDenominator:ℝ))*C)

theorem seriesPositive : 0≤series := by unfold series; positivity

theorem coefficientPositive (C : ℕ) : 0≤coefficient C := by
  unfold coefficient; exact mul_nonneg (mul_nonneg seriesPositive (by norm_num)) (by positivity)

theorem factorOne {s : ℕ} (h : 2≤s) (C d : ℕ) {c : ℝ} (hc : 0≤c) : 1≤factor C s c d := by
  apply Real.one_le_exp
  have root : 0≤cspExponent s := by unfold cspExponent; positivity
  exact mul_nonneg (mul_nonneg hc root) (by unfold decay; positivity)

theorem depthBound (C s : ℕ) (hs : 2≤s) :
    (limit C s:ℝ)≤((C:ℝ)+3)*Real.logb 2 s := by
  let h := limit C s
  have p : (2:ℝ)^h≤(2:ℝ)*((C:ℝ)*s+1) := by
    have cnt := ModulusParameters.population (C*s)
    change 2^h≤C*s+1+(C*s+1) at cnt
    exact_mod_cast (by omega : 2^h≤2*(C*s+1))
  have two : (2:ℝ)≤s := by exact_mod_cast hs
  have base : 2*((C:ℝ)*s+1)≤((C:ℝ)+1)*(s:ℝ)^2 := by nlinarith [mul_nonneg (show 0≤(C:ℝ) by positivity) (show 0≤(s:ℝ)*((s:ℝ)-2) by positivity)]
  have cap : (C:ℝ)+1≤(s:ℝ)^(C+1) := by
    have c : C+1≤2^(C+1) := (Nat.lt_two_pow_self (n:=C+1)).le
    exact_mod_cast c.trans (Nat.pow_le_pow_left hs _)
  have comp := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : (0:ℝ)<2^h)
    (p.trans (base.trans (mul_le_mul_of_nonneg_right cap (sq_nonneg _))))
  rw [←pow_add,Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at comp
  push_cast at comp
  calc (limit C s:ℝ) ≤ _ := comp
       _ = _ := by ring

theorem normalized (C s : ℕ) (hs : 2≤s) {a : ℕ} (bound : scale C s≤s^a) (d : ℕ) :
    (tariff C s (coefficient C) d:ℝ)≤(2:ℝ)^((a:ℝ)*Real.logb 2 s)*Real.exp ((coefficient C*cspExponent s)*(Real.sqrt 2/8)^d) := by
  have sPos : (0:ℝ)<s := by exact_mod_cast (by omega : 0<s)
  have aligned : (2:ℝ)^((a:ℝ)*Real.logb 2 s)=(s:ℝ)^a := by
    rw [mul_comm,Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) sPos,Real.rpow_natCast]
  rw [aligned]
  exact (tariffCap C s _ d (factorOne hs C d (coefficientPositive C))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (Real.exp_pos _).le)

end Ssc.D1.VisitCharges


