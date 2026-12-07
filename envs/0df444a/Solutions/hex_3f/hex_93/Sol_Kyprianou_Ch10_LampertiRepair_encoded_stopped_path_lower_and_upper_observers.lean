-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.encoded_stopped_path_lower_and_upper_observers
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:52:43.49621+00:00
-- url     : https://prove2.me/submissions/0315ea93-ec53-4bc8-86c0-d408cf52f649

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (z : ℝ) :
    let E := Time → ℝ × ℝ
    let r (q : ℚ) : Time := Real.toNNReal q
    let low (p : E) := ⨅ q : ℚ, if (p (r q)).2 ≠ 0 then (r q : Mass) else ⊤
    let up (p : E) := ⨅ q : ℚ, if (p (r q)).2 = 0 ∧ z < (p (r q)).1 then (r q : Mass) else ⊤
    Measurable low ∧ Measurable up ∧
    (∀ (p : E) (L : Mass), (∀ t : Time, (p t).2 ≠ 0 ↔ L ≤ (t : Mass)) → low p = L) ∧
    ∀ p : E,
      (∀ (t : Time) (a : Mass), (p t).2 = 0 → z < (p t).1 → (t : Mass) < a →
        ∃ q : ℚ, (r q : Mass) < a ∧ (p (r q)).2 = 0 ∧ z < (p (r q)).1) →
      up p = sInf {t : Mass | t ≠ ⊤ ∧ (p t.toNNReal).2 = 0 ∧ z < (p t.toNNReal).1} := by
  let E := Time → ℝ × ℝ
  let r (q : ℚ) : Time := Real.toNNReal q
  let f (q : ℚ) (p : E) := if (p (r q)).2 ≠ 0 then (r q : Mass) else ⊤
  let g (q : ℚ) (p : E) := if (p (r q)).2 = 0 ∧ z < (p (r q)).1 then (r q : Mass) else ⊤
  let low (p : E) := ⨅ q : ℚ, f q p
  let up (p : E) := ⨅ q : ℚ, g q p
  have he (q : ℚ) : Measurable (fun p : E => p (r q)) := measurable_pi_apply _
  have hf (q : ℚ) : Measurable (f q) :=
    measurable_const.piecewise (((measurable_snd.comp (he q)) (measurableSet_singleton 0)).compl)
      measurable_const
  have hg (q : ℚ) : Measurable (g q) :=
    measurable_const.piecewise (((measurable_snd.comp (he q)) (measurableSet_singleton 0)).inter
      (measurableSet_lt measurable_const (measurable_fst.comp (he q)))) measurable_const
  refine ⟨Measurable.iInf hf,Measurable.iInf hg,?_,?_⟩
  · intro p L hL
    change low p = L
    refine le_antisymm ?_ (le_iInf fun q => ?_)
    · by_contra! h
      obtain ⟨q,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
      have hh : low p ≤ f q p := iInf_le (fun q' => f q' p) q
      exact h₂.not_ge (hh.trans_eq (if_pos ((hL (r q)).mpr h₁.le)))
    · by_cases h : (p (r q)).2 ≠ 0
      · simpa only [f,if_pos h] using (hL (r q)).mp h
      · change L ≤ f q p; rw [show f q p = ⊤ from if_neg h]; exact le_top
  · intro p hp
    let S := {t : Mass | t ≠ ⊤ ∧ (p t.toNNReal).2 = 0 ∧ z < (p t.toNNReal).1}
    change up p = sInf S
    refine le_antisymm (le_sInf ?_) (le_iInf fun q => ?_)
    · intro t ht
      by_contra! h
      obtain ⟨q,hq,h₀,hz⟩ := hp t.toNNReal (up p) ht.2.1 ht.2.2 (by rwa [ENNReal.coe_toNNReal ht.1])
      have hh : up p ≤ g q p := iInf_le (fun q' => g q' p) q
      exact hq.not_ge (hh.trans_eq (if_pos ⟨h₀,hz⟩))
    · by_cases h : (p (r q)).2 = 0 ∧ z < (p (r q)).1
      · have hb : (r q : Mass) ∈ S := by simpa [S] using h
        simpa only [g,if_pos h] using sInf_le hb
      · simp [g,h]
