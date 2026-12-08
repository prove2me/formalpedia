-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.finiteActivityCoefficientLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:15:46.260583+00:00
-- url     : https://prove2.me/submissions/922f95fd-f77f-4697-a985-ad93e03f5336

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
open Filter
open scoped Topology
set_option autoImplicit false

theorem solution (θ : ℝ → ℝ) (d k : ℝ) (hd : 0 < d) (hk : k ≠ 0)
    (hθ : Tendsto θ atTop atTop)
    (hK : Tendsto (fun r => d*θ r-r) atTop (𝓝 k)) :
    Tendsto (fun r => r/(θ r*d)) atTop (𝓝 1) ∧
      Tendsto (fun r => r/(θ r*(θ r-r/d))) atTop (𝓝 (d^2/k)) := by
  have hTop : Tendsto (fun r => θ r*d) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hd).2 hθ
  have hOne : Tendsto (fun r => r/(θ r*d)) atTop (𝓝 1) := by
    have H := (tendsto_const_nhds (x := (1:ℝ))).sub (hK.div_atTop hTop)
    rw [sub_zero] at H
    apply H.congr'
    filter_upwards [hθ.eventually_gt_atTop 0] with r hr
    field_simp [hr.ne',hd.ne']
    ring
  refine ⟨hOne, ?_⟩
  have h2 : Tendsto (fun r => d^2/(d*θ r-r)) atTop (𝓝 (d^2/k)) :=
    tendsto_const_nhds.div hK hk
  have H := hOne.mul h2
  rw [one_mul] at H
  apply H.congr'
  filter_upwards [hθ.eventually_gt_atTop 0, hK.eventually_ne hk] with r hr hnonzero
  have hD : θ r-r/d ≠ 0 := by
    intro he
    apply hnonzero
    have H := (sub_eq_zero.mp he)
    have h := (eq_div_iff hd.ne').mp H
    linarith
  field_simp [hr.ne',hd.ne',hnonzero,hD]
