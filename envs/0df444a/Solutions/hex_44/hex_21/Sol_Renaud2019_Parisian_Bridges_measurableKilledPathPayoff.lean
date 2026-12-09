-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.measurableKilledPathPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:39:19.618691+00:00
-- url     : https://prove2.me/submissions/22054c4e-8bd0-4298-8c7d-7e64f8087cd9

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_c5.hex_b8.Thm_Renaud2019_Parisian_Bridges_measurablePathEvaluation
import Theorems.hex_ef.hex_a4.Thm_Renaud2019_Parisian_Bridges_dyadicStrictPassage
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution (p q a : ℝ) :
    ∃ G : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G ∧
      ∀ x : ℝ, ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        let T : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : a < x+f t), (t : ℝ≥0∞)
        G (x,f) = if T = ⊤ then 0 else
          ENNReal.ofReal (Real.exp (-q*T.toReal-p*(volume
            {s : ℝ | 0 < s ∧ s ≤ T.toReal ∧ x+f s.toNNReal < 0}).toReal)) := by
  classical
  obtain ⟨e,he,hE⟩ := Bridges.measurablePathEvaluation
  obtain ⟨τ,hτ,hT⟩ := Bridges.dyadicStrictPassage
  let Z := ℝ × (ℝ≥0 → ℝ)
  let T (z : Z) := τ (a-z.1,z.2)
  let v (z : Z × ℝ) := e (z.2.toNNReal,z.1.2)
  let S : Set (Z × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ (T z.1).toReal ∧ z.1.1 + v z < 0}
  let O (z : Z) := volume (Prod.mk z ⁻¹' S)
  have hTm : Measurable T := hτ.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hvm : Measurable v := he.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
    (measurable_snd.comp measurable_fst))
  have hs : MeasurableSet S := by
    refine (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd (hTm.ennreal_toReal.comp measurable_fst)).inter ?_)
    exact measurableSet_lt ((measurable_fst.comp measurable_fst).add hvm) measurable_const
  have hmO : Measurable O := measurable_measure_prodMk_left hs
  let G (z : Z) : ℝ≥0∞ := if T z = ⊤ then 0 else
    ENNReal.ofReal (Real.exp (-q*(T z).toReal-p*(O z).toReal))
  refine ⟨G, Measurable.ite (measurableSet_eq_fun hTm measurable_const) measurable_const
    (((measurable_const.mul hTm.ennreal_toReal).sub (measurable_const.mul hmO.ennreal_toReal)).exp.ennreal_ofReal), ?_⟩
  intro x f hf
  dsimp only
  have hTf : T (x,f) = ⨅ (t : ℝ≥0) (_ : a < x+f t), (t : ℝ≥0∞) := by
    dsimp [T]
    rw [hT f hf]
    simp only [sub_lt_iff_lt_add',add_comm x]
  have hOf : O (x,f) =
      volume {s : ℝ | 0 < s ∧ s ≤ (T (x,f)).toReal ∧ x+f s.toNNReal < 0} := by
    unfold O
    congr 1
    ext z
    simp only [mem_preimage, S, mem_ofPred_eq, Prod.mk.eta, v, hE f hf]
  simp only [G,hOf,hTf]
