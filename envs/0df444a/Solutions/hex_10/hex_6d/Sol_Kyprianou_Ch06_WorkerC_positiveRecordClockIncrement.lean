-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.positiveRecordClockIncrement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:06:42.608063+00:00
-- url     : https://prove2.me/submissions/4ac25330-0394-4c89-9ef6-f5cd94927082

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hContact : ∀ᵐ w ∂P, ∃ t : NNReal, 0 < t ∧
      t ∈ MaximumContactTimes X w) :
    ∃ t d : NNReal, 0 < d ∧
      0 < P {w | d < L t w - L 0 w} := by
  classical
  let D (n : Nat) : NNReal := 1 / ((n : NNReal) + 1)
  have hD (n : Nat) : 0 < D n := by dsimp [D]; positivity
  by_contra! h
  have hnull (n k : Nat) : P {w | D k < L (n : NNReal) w - L 0 w} = 0 :=
    le_antisymm (h (n : NNReal) (D k) (hD k)) bot_le
  have hae : ∀ᵐ w ∂P, ∀ n k : Nat, L (n : NNReal) w - L 0 w ≤ D k := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro k
    rw [ae_iff]
    simpa only [not_le] using hnull n k
  have hfalse : ∀ᵐ w ∂P, False := by
    filter_upwards [hae,hContact,hLocal.2.2.2.1] with w hw hc hl
    have hz (n : Nat) : L (n : NNReal) w - L 0 w = 0 := by
      by_contra hn
      have hp := bot_lt_iff_ne_bot.mpr hn
      obtain ⟨k,hk⟩ : ∃ k : Nat, D k < L (n : NNReal) w - L 0 w :=
        exists_nat_one_div_lt hp
      exact (not_lt_of_ge (hw n k)) hk
    have hconst (t : NNReal) : L t w = L 0 w := by
      obtain ⟨n,hn⟩ := exists_nat_ge t
      exact le_antisymm ((hl.2.1 hn).trans (tsub_eq_zero_iff_le.mp (hz n)))
        (hl.2.1 zero_le)
    obtain ⟨t,ht,hcontact⟩ := hc
    obtain ⟨f,hf,hsupp⟩ := hl.2.2
    let mu := f.measure + ENNReal.ofReal (L 0 w : Real) • Measure.dirac (0 : NNReal)
    have hs : t ∈ mu.support := by
      change t ∈ (f.measure + ENNReal.ofReal (L 0 w : Real) • Measure.dirac 0).support
      rw [hsupp]
      exact subset_closure hcontact
    have hm : f.measure (Ioc 0 (t+1)) = 0 := by
      rw [StieltjesFunction.measure_Ioc,hf,hf,hconst (t+1)]
      simp
    have hzero : mu (Ioo 0 (t+1)) = 0 := by
      have hnull : f.measure (Ioo 0 (t+1)) = 0 :=
        le_antisymm ((measure_mono (show Ioo 0 (t+1) ⊆ Ioc 0 (t+1) from
          fun r hr => ⟨hr.1,hr.2.le⟩)).trans_eq hm) bot_le
      simp [mu, Measure.add_apply, hnull, Measure.dirac_apply, measurableSet_Ioo]
    exact (ne_of_gt ((Measure.mem_support_iff_forall t).mp hs
      (Ioo 0 (t+1)) (Ioo_mem_nhds ht (by simp)))) hzero
  have hzero : P univ = 0 := by
    rw [ae_iff] at hfalse
    simpa using hfalse
  simpa using hzero
