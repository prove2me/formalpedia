-- Prove2me | solution 1 for Noba2021.Bridges.canonicalBarrierCashMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:35:12.504616+00:00
-- url     : https://prove2.me/submissions/3581ae35-b3a0-4a34-90e1-771aaa514b45

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_0f.hex_e8.Thm_Noba2021_Bridges_positiveWidthReflectionPath
import Theorems.hex_23.hex_ff.Thm_Noba2021_Bridges_cappedFiltrationCoordinate
import Theorems.hex_43.hex_34.Thm_Noba2021_Bridges_negativeTimeRegulatorZero
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
import Theorems.hex_b9.hex_b3.Thm_Noba2021_Bridges_measurableENNRealSubtypeExtension
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (a q : ℝ) (ha : 0 < a) (hq : 0 < q) :
    ∃ L R : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable L ∧ Measurable R ∧
      ∀ x : ℝ, ∀ p : ℝ≥0 → ℝ, IsCadlag p →
        let Y (t : ℝ) := if t < 0 then 0 else x+p t.toNNReal
        L (x,p)=discountedIntegral q (fun t => Lst Y a t) ∧
        R (x,p)=discountedIntegral q (fun t => Rst Y a t) := by
  let S : Set (ℝ × (ℝ≥0 → ℝ)) := {z | IsCadlag z.2}
  let Y (z : S) (t : ℝ) := if t < 0 then 0 else z.val.1+z.val.2 t.toNNReal
  have hy (z : S) : PathHyp (Y z) a :=
    Noba2021.Bridges.initialAtomPathHyp z.val.2 z.property z.val.1 a ha
  have hm (t : ℝ) : Measurable (fun z : S => Y z t) := by
    by_cases h : t < 0
    · simpa only [Y,if_pos h] using (measurable_const (a:=(0:ℝ)))
    · have h₁ : Measurable (fun z : S => z.val.1) := measurable_fst.comp measurable_subtype_coe
      have h₂ : Measurable (fun z : S => z.val.2 t.toNNReal) :=
        (measurable_pi_apply t.toNNReal).comp (measurable_snd.comp measurable_subtype_coe)
      have he : (fun z : S => Y z t) = (fun z : S => z.val.1+z.val.2 t.toNNReal) :=
        funext (fun z => if_neg h)
      rw [he]
      exact h₁.add h₂
  let A (z : S) (t : ℝ≥0) := Lst (Y z) a t
  let B (z : S) (t : ℝ≥0) := Rst (Y z) a t
  have hC (t : ℝ≥0) : Measurable (fun z : S => A z t) ∧ Measurable (fun z : S => B z t) :=
    Noba2021.Bridges.cappedFiltrationCoordinate Y a t t.coe_nonneg hy (fun s _ => hm s)
  have hreg (z : S) (C : ℝ → ℝ) (hC : ∃ U : StieltjesFunction ℝ, (U:ℝ→ℝ)=C)
      (h0 : ∀ t < 0, C t=0) :
      Monotone (fun t : ℝ≥0 => C t) ∧ 0 ≤ C (0:ℝ≥0) ∧
        ∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => C s) (Ici t) t := by
    obtain ⟨U,rfl⟩ := hC
    refine ⟨fun _ _ h => U.mono (by exact_mod_cast h),?_,fun t => ?_⟩
    · rw [← h0 (-1) (by norm_num)]
      exact U.mono (by norm_num)
    · exact (U.right_continuous (t:ℝ)).comp NNReal.continuous_coe.continuousWithinAt
        (fun _ hs => by exact_mod_cast hs)
  have hr (z : S) :
      (Monotone (A z) ∧ 0 ≤ A z 0 ∧ ∀ t, ContinuousWithinAt (A z) (Ici t) t) ∧
      (Monotone (B z) ∧ 0 ≤ B z 0 ∧ ∀ t, ContinuousWithinAt (B z) (Ici t) t) := by
    obtain ⟨U,V,hU,hV,_,_⟩ := (Noba2021.Bridges.positiveWidthReflectionPath (Y z) a (hy z)).2
    exact ⟨hreg z _ ⟨U,hU⟩ (fun t ht =>
      (Noba2021.Bridges.negativeTimeRegulatorZero (Y z) a (hy z).neg t ht).1),
      hreg z _ ⟨V,hV⟩ (fun t ht =>
      (Noba2021.Bridges.negativeTimeRegulatorZero (Y z) a (hy z).neg t ht).2)⟩
  have hCash (C : S → ℝ≥0 → ℝ) (hCm : ∀ t, Measurable (fun z => C z t))
      (hCr : ∀ z, Monotone (C z) ∧ 0 ≤ C z 0 ∧
        ∀ t, ContinuousWithinAt (C z) (Ici t) t) :
      Measurable (fun z => discountedIntegral q (C z)) := by
    obtain ⟨E,hEm,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
    have hP : Measurable (fun z : S × ℝ => (C z.1,z.2.toNNReal)) :=
      ((measurable_pi_lambda _ hCm).comp measurable_fst).prodMk
        (continuous_real_toNNReal.measurable.comp measurable_snd)
    have hCE : (fun z : S × ℝ => E (C z.1,z.2.toNNReal)) =
        fun z => C z.1 z.2.toNNReal :=
      funext (fun z => hE (C z.1) (hCr z.1).2.2 z.2.toNNReal)
    have hM : Measurable (fun z : S × ℝ => C z.1 z.2.toNNReal) :=
      hCE ▸ hEm.comp hP
    have hW : Measurable (fun z : S × ℝ =>
        ENNReal.ofReal (q*Real.exp (-q*z.2))) := by fun_prop
    have hh := (hW.mul hM.ennreal_ofReal).lintegral_prod_right'
      (ν := volume.restrict (Ici (0:ℝ)))
    have H (z : S) := Noba2021.Bridges.cashCumulativeLaplace (C z)
      (hCr z).1 (hCr z).2.1 (hCr z).2.2 q hq
    simp_rw [H]
    exact hh
  obtain ⟨L,hL,hLe⟩ := Noba2021.Bridges.measurableENNRealSubtypeExtension S
    (fun z => discountedIntegral q (A z)) (hCash A (fun t => (hC t).1) (fun z => (hr z).1))
  obtain ⟨R,hR,hRe⟩ := Noba2021.Bridges.measurableENNRealSubtypeExtension S
    (fun z => discountedIntegral q (B z)) (hCash B (fun t => (hC t).2) (fun z => (hr z).2))
  exact ⟨L,R,hL,hR,fun x p hp => ⟨hLe ⟨(x,p),hp⟩,hRe ⟨(x,p),hp⟩⟩⟩
