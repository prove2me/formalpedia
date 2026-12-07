-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.finite_lifetime_bounded_driver_excludes_population_infinity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:17:38.917075+00:00
-- url     : https://prove2.me/submissions/7f8d52b4-e659-405d-a7c1-9a8ed189ff80

import Theorems.hex_7e.hex_ea.Thm_Kyprianou_Ch10_ProgenyClock_reverse_population_upper_exit_agreement_at_finite_mass
import Theorems.hex_22.hex_fc.Thm_Kyprianou_Ch10_SupremumRepair_stopped_progeny_finite_at_finite_strict_upcross
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {D : Type*}
    (Y : CSBPRaw Ω) (w : Ω) (X : Time → D → ℝ) (d : D)
    (life : D → Mass) (a : Time)
    (hStart : Y.process 0 w ≤ (a : Mass))
    (hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w))
    (hRight : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hFinite : ∀ τ : Time, upcross Y a w = (τ : Mass) → Y.process τ w < ⊤)
    (hBound : ∀ t : Time, (t : Mass) < life d → X t d ≤ (a : ℝ))
    (hMatch : ∀ t : Time, lampertiReverse Y w t = Killing.atLifetime X life t d) :
    ∀ t : Time, Y.process t w ≤ (a : Mass) := by
  intro t
  by_contra! h
  have ht : 0 < t := by
    by_contra! hn
    have hz : t = 0 := le_antisymm hn zero_le
    exact h.not_ge (hz.symm ▸ hStart)
  have hu : upcross Y a w < ⊤ :=
    (sInf_le (show (t : Mass) ∈ {u : Mass | u ≠ ⊤ ∧ 0 < u ∧
      (a : Mass) < Y.process u.toNNReal w} from ⟨ENNReal.coe_ne_top,
      ENNReal.coe_pos.mpr ht,by simpa only [ENNReal.toNNReal_coe] using h⟩)).trans_lt
      ENNReal.coe_lt_top
  let τ := (upcross Y a w).toNNReal
  have hτ : upcross Y a w = (τ : Mass) := (ENNReal.coe_toNNReal hu.ne).symm
  have hAgree := Kyprianou.Ch10.ProgenyClock.reverse_population_upper_exit_agreement_at_finite_mass
    Y w a τ hStart hτ hPath hRight (hFinite τ hτ)
  have hTarget := Kyprianou.Ch10.SupremumRepair.stopped_progeny_finite_at_finite_strict_upcross Y w a hu
  rw [← hAgree] at hTarget
  obtain ⟨_,⟨u,⟨v,hv,hva⟩,rfl⟩,_⟩ := sInf_lt_iff.mp hTarget
  rw [hMatch u,Killing.atLifetime] at hv
  split at hv
  · rename_i hAlive
    have hx : X u d = v := Option.some.inj hv
    exact hva.not_ge (hx ▸ hBound u hAlive)
  · contradiction

