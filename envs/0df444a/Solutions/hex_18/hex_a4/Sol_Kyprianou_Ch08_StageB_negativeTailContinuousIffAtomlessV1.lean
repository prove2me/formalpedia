-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.negativeTailContinuousIffAtomlessV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:45:57.402237+00:00
-- url     : https://prove2.me/submissions/c9c8b653-7306-4e07-a961-172c0f898a20

import Theorems.hex_bc.hex_af.Thm_AvramDividend_Classical_continuousOn_measureReal_Iic_negative_of_finite_noAtoms
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (hsupp : ν (Ici (0 : ℝ)) = 0)
    (hfin : ∀ a : ℝ, a < 0 → ν (Iic a) ≠ ⊤) :
    ContinuousOn (fun x : ℝ => (ν (Iio (-x))).toReal) (Ioi 0) ↔
      ∀ a : ℝ, a < 0 → ν {a} = 0 := by
  have hUnion (a : ℝ) : Iio a ∪ {a} = Iic a := by
    ext x
    simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Iic]
    exact le_iff_lt_or_eq.symm
  have hAdd (a : ℝ) : ν (Iic a) = ν (Iio a) + ν {a} := by
    rw [← hUnion]
    apply measure_union
    · rw [Set.disjoint_left]
      intro x hx hxa
      exact (ne_of_lt hx) (Set.mem_singleton_iff.mp hxa)
    · exact measurableSet_singleton a
  have hfinIio (a : ℝ) (ha : a < 0) : ν (Iio a) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin a ha) (measure_mono Iio_subset_Iic_self)
  constructor
  · intro h a ha
    have hneg : MapsTo (fun x : ℝ => -x) (Iio (0 : ℝ)) (Ioi 0) :=
      fun x hx => show 0 < -x from neg_pos.mpr hx
    have hT : ContinuousOn (fun x : ℝ => (ν (Iio x)).toReal) (Iio 0) := by
      simpa only [Function.comp_def, neg_neg] using
        h.comp continuous_neg.continuousOn hneg
    have hlim' : Tendsto (fun x : ℝ => (ν (Iio x)).toReal) (𝓝[>] a) (𝓝 ((ν (Iio a)).toReal)) :=
      (hT a ha).tendsto.mono_left (nhdsWithin_le_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds ha)))
    have hn : ∀ᶠ x : ℝ in 𝓝[>] a, (ν (Iic a)).toReal ≤ (ν (Iio x)).toReal := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds ha)] with b hb hb0
      exact ENNReal.toReal_mono (hfinIio b hb0) (measure_mono (Iic_subset_Iio.mpr hb))
    have hle := ge_of_tendsto hlim' hn
    have hle2 := (ENNReal.toReal_le_toReal (hfin a ha) (hfinIio a ha)).mp hle
    have he := le_antisymm hle2 (measure_mono Iio_subset_Iic_self)
    have hsfin : ν {a} ≠ ⊤ := ne_top_of_le_ne_top (hfin a ha)
      (measure_mono (singleton_subset_iff.mpr (le_refl a)))
    have hreal := congrArg ENNReal.toReal he
    rw [hAdd, ENNReal.toReal_add (hfinIio a ha) hsfin] at hreal
    exact (ENNReal.toReal_eq_zero_iff _).1 (by linarith : (ν {a}).toReal = 0) |>.resolve_right hsfin
  · intro h
    let _ : NullSingletonClass ν := ⟨fun a => by
      by_cases ha : a < 0
      · exact h a ha
      · exact le_antisymm ((measure_mono (singleton_subset_iff.mpr (le_of_not_gt ha))).trans_eq hsupp) bot_le⟩
    have hneg : MapsTo (fun x : ℝ => -x) (Ioi (0 : ℝ)) (Iio 0) :=
      fun x hx => show -x < 0 from neg_neg_of_pos hx
    have hIic := AvramDividend.Classical.continuousOn_measureReal_Iic_negative_of_finite_noAtoms ν hfin
    refine (hIic.comp continuous_neg.continuousOn hneg).congr ?_
    intro x hx
    change (ν (Iio (-x))).toReal = (ν (Iic (-x))).toReal
    rw [hAdd, h (-x) (neg_neg_of_pos hx), add_zero]


