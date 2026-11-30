-- Prove2me | solution 1 for abs_log_sub_logTr_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:12.296366+00:00
-- url     : https://prove2.me/submissions/8a372757-3b07-4b12-9907-e873f9f619e3

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {t x : ℝ} (hx : 0 < x) (ht1 : t ≤ 1) :
    |Real.log x - logTr t x| ≤ if x < t then |Real.log x| else 0 := by
  unfold logTr
  split_ifs with h
  · rw [max_eq_right h.le]
    have h1 : Real.log x ≤ Real.log t := Real.log_le_log hx h.le
    have h2 : Real.log t ≤ 0 := Real.log_nonpos (hx.trans h).le ht1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left (not_lt.1 h)]; simp
