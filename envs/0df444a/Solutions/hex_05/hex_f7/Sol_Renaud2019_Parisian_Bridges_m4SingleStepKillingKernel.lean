-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4SingleStepKillingKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:19:54.803184+00:00
-- url     : https://prove2.me/submissions/66632d08-6d59-4f5f-907d-b781bab53254

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_c5.hex_b8.Thm_Renaud2019_Parisian_Bridges_measurablePathEvaluation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- A fixed dividend-free interval has a measurable continuation payoff on
coordinate path space. With a monotone continuation value, the payoff is
monotone in the post-payment reserve. -/
theorem solution (h : ℝ≥0) (p q : ℝ) (hp : 0 ≤ p) (V : ℝ → ℝ≥0∞)
    (hV : Monotone V) (hVm : Measurable V) :
    ∃ G : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G ∧
      (∀ f, Monotone (fun z => G (z,f))) ∧
      ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        ∀ x : ℝ, G (x,f) = ENNReal.ofReal
          (Real.exp (-q*(h:ℝ)-p*(negativeOccupation (fun s (_ : Unit) => x+f s) h ()).toReal))
          * V (x+f h) := by
  obtain ⟨e,he,hE⟩ := Bridges.measurablePathEvaluation
  let Z := ℝ × (ℝ≥0 → ℝ)
  let A : Set (Z × ℝ) := {y | 0 < y.2 ∧ y.2 ≤ (h:ℝ) ∧ y.1.1 + e (y.2.toNNReal,y.1.2) < 0}
  let O (z : Z) := volume (Prod.mk z ⁻¹' A)
  let G (z : Z) := ENNReal.ofReal (Real.exp (-q*(h:ℝ)-p*(O z).toReal))*V (z.1+z.2 h)
  have he' : Measurable (fun y : Z × ℝ => e (y.2.toNNReal,y.1.2)) :=
    he.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst.snd)
  have ht : Measurable (fun y : Z × ℝ => y.2) := measurable_snd
  have hx : Measurable (fun y : Z × ℝ => y.1.1) := measurable_fst.fst
  have hA : MeasurableSet A := (measurableSet_lt measurable_const ht).inter
    ((measurableSet_le ht measurable_const).inter
    (measurableSet_lt (hx.add he') measurable_const))
  have hO : Measurable O := measurable_measure_prodMk_left hA
  have hdiscount : Measurable (fun z : Z => -q*(h:ℝ)-p*(O z).toReal) := by
    exact measurable_const.sub (hO.ennreal_toReal.const_mul p)
  have heval : Measurable (fun z : Z => z.2 h) :=
    (measurable_pi_apply h).comp measurable_snd
  have hvalue : Measurable (fun z : Z => V (z.1+z.2 h)) :=
    hVm.comp (measurable_fst.add heval)
  have hm : Measurable G := hdiscount.exp.ennreal_ofReal.mul hvalue
  refine ⟨G,hm,?_,?_⟩
  · intro f x y hxy
    have hsub : Prod.mk (y,f) ⁻¹' A ⊆ Prod.mk (x,f) ⁻¹' A := by
      intro z hz
      exact ⟨hz.1,hz.2.1,(add_le_add_left hxy _).trans_lt hz.2.2⟩
    have hfin : O (x,f) ≠ ⊤ := ne_of_lt
      ((measure_mono (μ := volume) (show Prod.mk (x,f) ⁻¹' A ⊆ Icc (0:ℝ) (h:ℝ) from
        fun t ht => ⟨ht.1.le,ht.2.1⟩)).trans_lt isCompact_Icc.measure_lt_top)
    have hOxy : (O (y,f)).toReal ≤ (O (x,f)).toReal := ENNReal.toReal_mono hfin (measure_mono hsub)
    apply mul_le_mul'
    · apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hOxy hp) _
    · exact hV (add_le_add_left hxy _)
  · intro f hf x
    have H : O (x,f) = negativeOccupation (fun s (_ : Unit) => x+f s) h () := by
      unfold O negativeOccupation
      congr 1
      ext t
      change (0 < t ∧ t ≤ (h:ℝ) ∧ x+e (t.toNNReal,f) < 0) ↔ _
      rw [hE f hf]
      rfl
    unfold G
    rw [H]
