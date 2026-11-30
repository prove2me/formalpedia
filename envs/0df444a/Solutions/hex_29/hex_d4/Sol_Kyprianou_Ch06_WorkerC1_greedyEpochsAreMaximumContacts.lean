-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.greedyEpochsAreMaximumContacts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T08:10:27.387142+00:00
-- url     : https://prove2.me/submissions/0ff045a7-010d-4386-ba7d-39d96095c33b

import Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open Set ProbabilityTheory
open scoped Topology

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      MeasurableSet[F t] A)
    (d : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w})) :
    ∀ᵐ w ∂P, ∀ n i, T n i w ≠ ⊤ →
      (T n i w).untopD 0 ∈ MaximumContactTimes X w := by
  classical
  have hMr := (WorkerC.runningMaximumAdaptedRightContinuous P (fun _ => m) X hX
    ⟨monotone_const,fun _ => le_rfl⟩
    (fun _ E hE => hF.1.2 0 E (hComplete 0 E hE)) hX.1).2
  filter_upwards [hX.2.2.2.2,hMr] with w hrc hmax
  have hatt (n i : Nat) (hf : T n i w ≠ ⊤) :
      (T n i w).untopD 0 ∈ MaximumContactTimes X w := by
    cases i with
    | zero => simp [hT0,MaximumContactTimes,runningMaximum]
    | succ i =>
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
      rw [← hu,WithTop.untopD_coe]
      by_contra hn
      have hn' : X u w ≠ runningMaximum X u w := hn
      have hcont := (hrc u).1.sub (hmax u)
      have hp := hcont.preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds (show X u w-runningMaximum X u w ∉ ({0} : Set Real) from by simpa [sub_eq_zero] using hn'))
      obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
      obtain ⟨b,hub,hvb⟩ := exists_Ico_subset_of_mem_nhds hV ⟨u+1,by simp⟩
      have hle : (b : WithTop NNReal) ≤ T n (i+1) w := by
        rw [hRec]
        apply le_sInf
        rintro _ ⟨r,hr,rfl⟩
        apply WithTop.coe_le_coe.mpr
        by_contra! hrb
        have hru : (u : WithTop NNReal) ≤ (r : WithTop NNReal) :=
          hu.trans_le (by rw [hRec]; exact sInf_le ⟨r,hr,rfl⟩)
        have hru' := WithTop.coe_le_coe.mp hru
        have hh := hsub ⟨hvb ⟨hru',hrb⟩,hru'⟩
        have hc : X r w = runningMaximum X r w := hr.2
        exact hh (by simp [hc])
      exact (not_le_of_gt hub) (WithTop.coe_le_coe.mp (hle.trans_eq hu.symm))
  exact hatt
