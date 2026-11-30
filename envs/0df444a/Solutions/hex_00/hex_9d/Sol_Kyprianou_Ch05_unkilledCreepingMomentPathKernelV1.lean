-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledCreepingMomentPathKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:30:02.298669+00:00
-- url     : https://prove2.me/submissions/d6f0b00e-1c97-43d3-948f-d92b940fcd01

import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal) (hKilled : IsKilledSubordinator P Y death 0)
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (E : (NNReal → ℝ) × NNReal → ℝ) (hEm : Measurable E)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
      ∀ t, E (f,t) = f t)
    (alpha x : ℝ) (ha : 0 ≤ alpha) (hx : 0 < x) :
    exponentialCreepingMoment P Y death alpha x =
      (∫⁻ f, if E (f,(T (x,f)).toNNReal) = x ∧ T (x,f) ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-alpha * (T (x,f)).toReal)) else 0
        ∂(P.map (fun w t => Y t w))).toReal  := by
  classical
  let W : Omega → (NNReal → ℝ) := fun w t => Y t w
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  let A : (NNReal → ℝ) → ENNReal := fun f => T (x,f)
  have hA : Measurable A := hTm.comp (measurable_const.prodMk measurable_id)
  let G : (NNReal → ℝ) → ℝ := fun f =>
    if E (f,(A f).toNNReal) = x ∧ A f ≠ ⊤ then
      Real.exp (-alpha*(A f).toReal) else 0
  have hG : Measurable G := Measurable.ite
    ((measurableSet_eq_fun (hEm.comp (measurable_id.prodMk
      (ENNReal.measurable_toNNReal.comp hA))) measurable_const).inter
      (measurableSet_eq_fun hA measurable_const).compl) (by fun_prop) measurable_const
  have he : (fun w => if PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0
      then Real.exp (-alpha*(passageFiniteTime Y death x w : ℝ)) else 0) =ᵐ[P]
      fun w => G (W w) := by
    filter_upwards [hKilled.1.2,hKilled.1.1.cadlag_ae] with w hm hcad
    have hclock := strictKilledClockFromUnkilledV1 Y death x w (A (W w))
      (hT x _ hx hm (congrFun hKilled.1.1.start_zero w))
    have hdeath := hKilled.2.2.2.1 rfl w
    have hev := hE (W w) (fun t => (hcad t).1) (A (W w)).toNNReal
    by_cases hf : A (W w) = ⊤
    · have hn : ¬ A (W w) < (death w : ENNReal) := by rw [hf]; exact not_lt_of_ge le_top
      rw [if_neg hn] at hclock
      have hp : ¬ PassageFinite Y death x w := fun h => h hclock
      simp [G,hf,hp]
    · have hl : A (W w) < (death w : ENNReal) := by
        rw [hdeath]
        exact lt_top_iff_ne_top.mpr hf
      rw [if_pos hl] at hclock
      have hp : PassageFinite Y death x w := by
        unfold PassageFinite
        rw [hclock]
        exact hf
      have ht : passageFiniteTime Y death x w = (A (W w)).toNNReal :=
        congrArg ENNReal.toNNReal hclock
      have hreal : ((A (W w)).toNNReal : ℝ) = (A (W w)).toReal := rfl
      simp [G,hp,passageOvershoot,ht,hev,hf,sub_eq_zero,W,hreal]
  unfold exponentialCreepingMoment
  rw [integral_congr_ae he]
  have hn : ∀ᵐ w ∂P, 0 ≤ G (W w) := by
    exact Eventually.of_forall fun w => by dsimp [G]; split <;> positivity
  rw [integral_eq_lintegral_of_nonneg_ae hn
    (hG.aemeasurable.comp_aemeasurable hW).aestronglyMeasurable]
  have hM : AEMeasurable (fun f => ENNReal.ofReal (G f)) (P.map W) :=
    (ENNReal.measurable_ofReal.comp hG).aemeasurable
  change (∫⁻ w, (fun f => ENNReal.ofReal (G f)) (W w) ∂P).toReal = _
  rw [← lintegral_map' hM hW]
  congr 1
  apply lintegral_congr
  intro f
  dsimp [G,A]
  split <;> simp_all
