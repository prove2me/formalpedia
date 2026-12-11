-- Prove2me | solution 1 for Mata2024.Bridges.stoppedRegulatorPrefixCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:44.288279+00:00
-- url     : https://prove2.me/submissions/c3f2083c-2eb9-4d57-a4ed-92f02bf6d805

import Theorems.hex_d6.hex_e0.Thm_Mata2024_Bridges_rawObservedLeftLimitBefore
import Theorems.hex_64.hex_45.Thm_Mata2024_Bridges_stoppedRegulatorDiscountDecompose
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {U : Type} [MeasurableSpace U] (g : ℝ≥0×U → ℝ) (hg : Measurable g)
    (q : ℝ) (hq : 0 < q) :
    ∃ G : U×ℝ → ℝ≥0∞, Measurable G ∧
      ∀ (u : U) (A : ℝ≥0 → ℝ),
        Monotone A → 0 ≤ A 0 → (∀ t, ContinuousWithinAt A (Ici t) t) →
        ∀ a ≥ 0, (∀ t : ℝ≥0, (t:ℝ) < a → A t = g (t,u)) → G (u,a) = ∫⁻ s in Ico (0:ℝ) a, ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure A := by
  obtain ⟨ℓ,hℓ,hleft⟩ := Mata2024.Bridges.rawObservedLeftLimitBefore g hg
  let Q (t : ℝ) := ENNReal.ofReal (q*Real.exp (-q*t))
  have hE (p : ℝ) : Measurable (fun t : ℝ => Real.exp (-p*t)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hQ : Measurable Q := ENNReal.measurable_ofReal.comp ((hE q).const_mul q)
  let H (z : (U×ℝ)×ℝ) :=
    if 0 ≤ z.2 ∧ z.2 < z.1.2 then Q z.2 * ENNReal.ofReal (g (z.2.toNNReal,z.1.1)) else 0
  have hmH : Measurable H := by
    refine Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))) ?_ measurable_const
    exact (hQ.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp
      (hg.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))))
  let G (z : U×ℝ) := (∫⁻ t,H (z,t)) +
    ENNReal.ofReal (Real.exp (-q*z.2))*ENNReal.ofReal (ℓ (z.2,z.1))
  refine ⟨G,hmH.lintegral_prod_right'.add
    ((ENNReal.measurable_ofReal.comp ((hE q).comp measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp (hℓ.comp (measurable_snd.prodMk measurable_fst)))),?_⟩
  intro u A hA hA0 hAc a ha he
  obtain ⟨B,hB,hB0,h⟩ := Mata2024.Bridges.stoppedRegulatorDiscountDecompose A hA hA0 hAc q hq
  have hL : ℓ (a,u) = Function.leftLim B a :=
    hleft u B hB0 a (fun t ht => (hB t).trans (he t ht))
  change _ + ENNReal.ofReal (Real.exp (-q*a))*ENNReal.ofReal (ℓ (a,u)) = _
  rw [h a ha, hL]
  congr 1
  have hI (t : ℝ) : H ((u,a),t) = (Ico (0:ℝ) a).indicator (fun s => Q s * ENNReal.ofReal (g (s.toNNReal,u))) t := by
    simp [H,indicator_apply,mem_Ico]
  simp_rw [hI]
  rw [lintegral_indicator measurableSet_Ico]
  apply setLIntegral_congr_fun measurableSet_Ico
  intro t ht
  change Q t*ENNReal.ofReal (g (t.toNNReal,u)) =
    Q t*ENNReal.ofReal (A t.toNNReal)
  rw [← he t.toNNReal (by simpa only [Real.coe_toNNReal _ ht.1] using ht.2)]
