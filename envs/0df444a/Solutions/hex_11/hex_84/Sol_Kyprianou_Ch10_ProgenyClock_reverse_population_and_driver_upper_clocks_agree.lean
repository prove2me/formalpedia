-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.reverse_population_and_driver_upper_clocks_agree
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:18:24.078394+00:00
-- url     : https://prove2.me/submissions/415b6ffc-fe47-4bdc-95dd-992bc936cc65

import Theorems.hex_7e.hex_ea.Thm_Kyprianou_Ch10_ProgenyClock_reverse_population_upper_exit_agreement_at_finite_mass
import Theorems.hex_6a.hex_9c.Thm_Kyprianou_Ch10_ProgenyClock_killed_driver_upper_clock_eq_truncated_strict_entry
import Theorems.hex_4c.hex_38.Thm_Kyprianou_Ch10_ProgenyClock_reverse_high_observation_is_after_population_exit_clock
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {ΩX : Type*}
    (Y : CSBPRaw Ω) (w : Ω) (X : Time → ΩX → ℝ) (v : ΩX)
    (life : ΩX → Mass) (a : Time)
    (hStart : Y.process 0 w ≤ (a : Mass))
    (hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w))
    (hRight : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hFiniteMass : ∀ τ : Time, upcross Y a w = (τ : Mass) → Y.process τ w < ⊤)
    (hMatch : ∀ t : Time, lampertiReverse Y w t = Killing.atLifetime X life t v) :
    (if upcross Y a w = ⊤ then ⊤ else stoppedProgenyV3 Y w (upcross Y a w)) =
      (let σ := sInf {t : Mass | t ≠ ⊤ ∧ (a : ℝ) < X t.toNNReal v}
       if σ < life v then σ else ⊤) := by
  let U := (fun u : Time => (u : Mass)) '' {u : Time |
    ∃ r : ℝ, lampertiReverse Y w u = some r ∧ (a : ℝ) < r}
  let σ : Mass := sInf {t : Mass | t ≠ ⊤ ∧ (a : ℝ) < X t.toNNReal v}
  change _ = (if σ < life v then σ else ⊤)
  have hD : sInf U = (if σ < life v then σ else ⊤) := by
    simp only [U,hMatch]
    exact Kyprianou.Ch10.ProgenyClock.killed_driver_upper_clock_eq_truncated_strict_entry X life v a
  rw [← hD]
  by_cases hu : upcross Y a w = ⊤
  · rw [if_pos hu]
    symm
    apply top_unique
    by_contra! h
    obtain ⟨_,⟨u,⟨r,hr,ha⟩,rfl⟩,_⟩ := sInf_lt_iff.mp h
    exact (Kyprianou.Ch10.ProgenyClock.reverse_high_observation_is_after_population_exit_clock Y w a u r hStart hr ha).1.ne hu
  · rw [if_neg hu]
    let τ := (upcross Y a w).toNNReal
    have hτ : upcross Y a w = (τ : Mass) := (ENNReal.coe_toNNReal hu).symm
    exact (Kyprianou.Ch10.ProgenyClock.reverse_population_upper_exit_agreement_at_finite_mass
      Y w a τ hStart hτ hPath hRight (hFiniteMass τ hτ)).symm

