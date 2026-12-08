-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_above_barrier_terminal_transport
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:57:44.103781+00:00
-- url     : https://prove2.me/submissions/12911e03-a038-459b-9207-3628f3755b06

import Theorems.hex_e0.hex_1b.Thm_AvramDividend_Classical_barrierStrategy_above_positive_time_formula
import Theorems.hex_32.hex_b4.Thm_AvramDividend_Classical_barrierStrategy_admissibleLe_nonnegative_barrier
import Theorems.hex_31.hex_d6.Thm_AvramDividend_Classical_barrierStrategy_right_continuous_above_barrier_positive_time
import Theorems.hex_17.hex_85.Thm_AvramDividend_Classical_rightLimit_eq_of_monotone_right_continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x b S K : ℝ) (hb : 0 ≤ b) (hbx : b < x) :
    LoeffenRenaud2010.admissible X x (barrierStrategy X x b) ∧
    LoeffenRenaud2010.discountedTerminal X q x S K (barrierStrategy X x b) =
      LoeffenRenaud2010.discountedTerminal X q b S K (barrierStrategy X b b) := by
  let D := barrierStrategy X x b
  let E := barrierStrategy X b b
  have hD : IsAdmissible X x D :=
    (AvramDividend.Classical.barrierStrategy_admissibleLe_nonnegative_barrier X x b (hb.trans hbx.le) hb).1
  have hE : IsAdmissible X b E :=
    (AvramDividend.Classical.barrierStrategy_admissibleLe_nonnegative_barrier X b b hb hb).1
  have hpos (w : Ω) (t : ℝ≥0) (ht : 0 < t) : D t w = x-b + E t w :=
    AvramDividend.Classical.barrierStrategy_above_positive_time_formula X x b hb hbx w t ht
  have hR (w : Ω) (t : ℝ≥0) : rightLimit D t w = x-b + rightLimit E t w := by
    letI : Nonempty (Ioi t) := ⟨⟨t+1,by simp⟩⟩
    let e : ℝ ≃o ℝ := {
      toEquiv := Equiv.addLeft (x-b)
      map_rel_iff' := by intro a z; change x-b+a ≤ x-b+z ↔ a ≤ z; exact add_le_add_iff_left _
    }
    have hB : BddBelow (range fun s : Ioi t => E s w) :=
      ⟨E 0 w, by rintro _ ⟨s,rfl⟩; exact hE.1.2.1 w zero_le⟩
    unfold rightLimit
    calc
      (⨅ s : Ioi t, D s w) = ⨅ s : Ioi t, e (E s w) := by
        congr 1
        funext s
        exact hpos w s (zero_le.trans_lt s.2)
      _ = x-b + ⨅ s : Ioi t, E s w := (e.map_ciInf hB).symm
  have hτ (w : Ω) : ruinTime X x D w = ruinTime X b E w := by
    have H (t : ℝ≥0) : riskProcess X x D t w < 0 ↔ riskProcess X b E t w < 0 := by
      by_cases ht : 0 < t
      · change x + X.X t w - D t w < 0 ↔ b + X.X t w - E t w < 0
        rw [hpos w t ht]
        constructor <;> intro H <;> linarith
      · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
        simp [ht0,riskProcess,hD.1.1,hE.1.1,X.X_zero,not_lt_of_ge hb,not_lt_of_ge (hb.trans hbx.le)]
    unfold ruinTime
    simp_rw [H]
  refine ⟨⟨hD,?_⟩,?_⟩
  · intro w t ht hr
    exact AvramDividend.Classical.rightLimit_eq_of_monotone_right_continuous D w t
      (hD.1.2.1 w)
      (AvramDividend.Classical.barrierStrategy_right_continuous_above_barrier_positive_time X x b hb hbx w t ht)
  · funext w
    have hS : LoeffenRenaud2010.terminalSurplus X x D w =
        LoeffenRenaud2010.terminalSurplus X b E w := by
      unfold LoeffenRenaud2010.terminalSurplus
      rw [hτ w]
      dsimp only
      rw [hR]
      ring
    change LoeffenRenaud2010.discountedTerminal X q x S K D w =
      LoeffenRenaud2010.discountedTerminal X q b S K E w
    unfold LoeffenRenaud2010.discountedTerminal
    simp only [hτ w,hS]
