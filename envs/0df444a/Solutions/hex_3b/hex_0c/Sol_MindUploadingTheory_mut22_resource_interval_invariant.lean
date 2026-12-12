-- Prove2me | solution 1 for MindUploadingTheory.mut22_resource_interval_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:04:29.330575+00:00
-- url     : https://prove2.me/submissions/74ad8bfa-7c97-4902-a4b4-c41217fbf102

import Definitions.hex_5d.hex_e6.Def_MUT_ShortTermSynapse
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MindUploadingTheory

theorem solution (p : MUT_STPParameter) (hp : MUT_STPValid p) (r d : ℝ)
    (hr : 0 ≤ r ∧ r ≤ 1) (hd : 0 ≤ d) :
    0 ≤ MUT_STPNext p r d ∧ MUT_STPNext p r d ≤ 1 := by
  obtain ⟨_, h0, h1, hτ, _, _⟩ := hp
  have he0 : 0 ≤ Real.exp (-d / p.recovery) := (Real.exp_pos _).le
  have he1 : Real.exp (-d / p.recovery) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hτ.le)
  have hcoef0 : 0 ≤ 1 - p.release := sub_nonneg.mpr h1
  have hcoef1 : (1 - p.release) * r ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hr.2 hcoef0
    linarith
  have hb0 : 0 ≤ 1 - (1 - p.release) * r := sub_nonneg.mpr hcoef1
  have hb1 : 1 - (1 - p.release) * r ≤ 1 := by
    linarith [mul_nonneg hcoef0 hr.1]
  unfold MUT_STPNext
  exact ⟨sub_nonneg.mpr (by simpa using mul_le_mul hb1 he1 he0 zero_le_one),
    sub_le_self _ (mul_nonneg hb0 he0)⟩
