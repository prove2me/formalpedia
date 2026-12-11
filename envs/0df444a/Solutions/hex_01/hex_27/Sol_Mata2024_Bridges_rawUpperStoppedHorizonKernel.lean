-- Prove2me | solution 1 for Mata2024.Bridges.rawUpperStoppedHorizonKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:19.463978+00:00
-- url     : https://prove2.me/submissions/aa0621b7-ee98-4d28-8348-3f1c58d9c871

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f6.hex_8b.Thm_Mata2024_Bridges_rawUpperStateClockJoint
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (b q : ℝ) (hb : 0≤b) (f : ℝ→ℝ) (hf : Measurable f) :
    ∃ (Z : (ℝ×(ℝ≥0→ℝ))×ℝ≥0→ℝ) (T : ℝ×(ℝ≥0→ℝ)→ℝ≥0∞)
      (G : (ℝ×(ℝ≥0→ℝ))×ℝ≥0∞→ℝ), Measurable Z ∧ Measurable T ∧ Measurable G ∧
      ∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        (∀ t,Z ((x,p),t)=Y t ()) ∧ T (x,p)=(strictBelow Y 0 ():ℝ≥0∞) ∧
        ∀ s : ℝ≥0∞,G ((x,p),s)=∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞) < min (strictBelow Y 0 () : ℝ≥0∞) s
          then Real.exp (-q*t)*f (Y t.toNNReal ()) else 0 := by
  obtain ⟨Z,T,hmZ,hmT,h⟩ := Mata2024.Bridges.rawUpperStateClockJoint b hb
  let K (z : ((ℝ×(ℝ≥0→ℝ))×ℝ≥0∞)×ℝ) : ℝ :=
    if (z.2.toNNReal:ℝ≥0∞) < min (T z.1.1) z.1.2
    then Real.exp (-q*z.2)*f (Z (z.1.1,z.2.toNNReal)) else 0
  have hmK : Measurable K :=
    Measurable.ite (measurableSet_lt
      (measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal)
      ((hmT.comp (measurable_fst.comp measurable_fst)).min (measurable_snd.comp measurable_fst)))
      (((measurable_snd.const_mul (-q)).exp).mul
        (hf.comp (hmZ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd.real_toNNReal))))
      measurable_const
  refine ⟨Z,T,fun z => ∫ t in Ici (0:ℝ),K (z,t),hmZ,hmT,
    hmK.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  intro x p hp h0
  have H := h x p hp h0
  dsimp only at H ⊢
  refine ⟨H.1,H.2,?_⟩
  intro s
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  dsimp only [K]
  rw [H.1,H.2]
  congr 1 <;> try exact Subsingleton.elim _ _
