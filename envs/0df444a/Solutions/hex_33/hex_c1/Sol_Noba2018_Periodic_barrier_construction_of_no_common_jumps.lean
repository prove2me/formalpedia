-- Prove2me | solution 1 for Noba2018.Periodic.barrier_construction_of_no_common_jumps
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:50:25.884265+00:00
-- url     : https://prove2.me/submissions/9b77cecf-cac0-4e5c-b27a-9b83e3fb998d

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e6.hex_81.Thm_Noba2018_Periodic_barrier_record_payment_geometry
import Theorems.hex_74.hex_c5.Thm_Noba2018_Periodic_barrier_paid_adapted
import Theorems.hex_ff.hex_9f.Thm_Noba2018_Periodic_paid_path_geometry
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_4a.hex_78.Thm_AvramDividend_Classical_avram_wave3_04_stronglyAdapted_leftLim_of_exists_leftLimits
import Theorems.hex_ed.hex_80.Thm_AvramDividend_Classical_avram_wave3_04_leftLim_leftContinuous_of_exists_leftLimits
import Theorems.hex_5a.hex_e1.Thm_AvramDividend_Classical_avram_wave3_04_strongAdapted_leftContinuous_predictable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hClockCont : ∀ᵐ ω ∂P, ∀ n, ContinuousAt (fun t => L.X t ω) (T n ω))
    (hstop : ∀ n t, MeasurableSet[𝓕 t] {ω | T n ω ≤ t})
    (hXeval : ∀ n : ℕ, Measurable (fun ω => L.X (T n ω) ω))
    (x b : ℝ) (hb : 0 ≤ b) :
    IsPolicy L x T (barrierPayments L x b T) ∧
    (∀ ω n, barrierPayments L x b T n ω = max 0
      (available L x T (barrierPayments L x b T) n ω-b)) ∧
    (∀ ω n, reserve L x T (barrierPayments L x b T) (T n ω) ω =
      min b (available L x T (barrierPayments L x b T) n ω)) := by
  let a := barrierPayments L x b T
  have hRecord (n : ℕ) : Measurable (fun ω => barrierRecord L x b T ω n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact ih.max ((measurable_const.add (hXeval n)).sub measurable_const)
  have ha (n : ℕ) : Measurable (a n) := (hRecord (n+1)).sub (hRecord n)
  have hh (ω : Ω) := barrier_record_payment_geometry L x b T ω (hT.2.2.1 ω).2.1
  have hf (ω : Ω) (n : ℕ) := (hh ω).2.2.1 n
  let U := reserve L x T a
  let V := fun t ω => Function.leftLim (U · ω) t
  let v := fun t ω => max 0 (V t ω-b)
  have hP (ω : Ω) := paid_path_geometry T a ω
    (hT.2.2.1 ω).1 (hT.2.2.1 ω).2.1 (hT.2.2.1 ω).2.2
  have hPaidMon (ω : Ω) : Monotone (fun t => paid T a t ω) :=
    (hP ω).2.2 fun n => by change 0 ≤ barrierPayments L x b T n ω; rw [hf]; exact le_max_left _ _
  have hUR (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (U · ω) (Ici t) t :=
    (continuousWithinAt_const.add (L.rightCont ω t)).sub ((hP ω).1 t)
  have hUL (ω : Ω) (t : ℝ≥0) (ht : 0 < t) :
      ∃ l : ℝ, Tendsto (U · ω) (𝓝[<] t) (𝓝 l) := by
    obtain ⟨l,hl⟩ := L.leftLim ω t ht
    exact ⟨_,(tendsto_const_nhds.add hl).sub ((hPaidMon ω).tendsto_leftLim t)⟩
  have hD := barrier_paid_adapted L x b T (fun ω => (hT.2.2.1 ω).2.1) hstop
  have hU : StronglyAdapted 𝓕 U :=
    (show Adapted 𝓕 U from fun t => (measurable_const.add (L.adapted t)).sub (hD t)).stronglyAdapted
  have hV : StronglyAdapted 𝓕 V :=
    avram_wave3_04_stronglyAdapted_leftLim_of_exists_leftLimits U hU hUL
  have hv : Adapted 𝓕 v := fun t => measurable_const.max ((hV t).measurable.sub measurable_const)
  have hvL (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (v · ω) (Iic t) t :=
    continuousWithinAt_const.max
      ((avram_wave3_04_leftLim_leftContinuous_of_exists_leftLimits (U · ω)
        (hUL ω) t).sub continuousWithinAt_const)
  have hvP := (avram_wave3_04_strongAdapted_leftContinuous_predictable hv.stronglyAdapted hvL)
  have hpre : 𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun A hA => (measurableSet_singleton _).prod (𝓕.le _ _ hA))
      (fun s A hA => measurableSet_Ioi.prod (𝓕.le _ _ hA))
  have hvM : Measurable (Function.uncurry v) := hvP.measurable.mono hpre le_rfl
  have hvR (ω : Ω) (t : ℝ≥0) : ∃ l : ℝ, Tendsto (v · ω) (𝓝[>] t) (𝓝 l) := by
    have hu := (hUR ω t).mono Ioi_subset_Ici_self
    have h' : Tendsto (V · ω) (𝓝[>] t) (𝓝 (U t ω)) := by
      apply (closed_nhds_basis (U t ω)).tendsto_right_iff.2
      rintro A ⟨hA,hAc⟩
      obtain ⟨u,htu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hu hA)
      filter_upwards [Ioo_mem_nhdsGT htu] with s hs
      exact hAc.mem_of_mapClusterPt (mapClusterPt_leftLim _ _)
        (mem_of_superset (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2)) hsub)
    exact ⟨_,tendsto_const_nhds.max (h'.sub_const b)⟩
  refine ⟨⟨ha,?_,v,hv,hvM,hvL,hvR,?_⟩,hf,fun ω n => (hh ω).2.2.2 n⟩
  · exact ae_of_all _ fun ω n => by
      rw [hf]
      exact ⟨le_max_left _ _,max_le_max le_rfl (sub_le_self _ hb)⟩
  · filter_upwards [hClockCont] with ω hω
    intro n
    haveI : (𝓝[<] (T n ω)).NeBot := nhdsLT_neBot_of_exists_lt
      ⟨0,(hT.2.2.1 ω).1.trans_le ((hT.2.2.1 ω).2.1.monotone (Nat.zero_le n))⟩
    have he : V (T n ω) ω = available L x T a n ω :=
      leftLim_eq_of_tendsto ((tendsto_const_nhds.add (hω n).continuousWithinAt).sub ((hP ω).2.1 n))
    exact (hf ω n).trans (by rw [show v (T n ω) ω = max 0 (V (T n ω) ω-b) from rfl,he])


