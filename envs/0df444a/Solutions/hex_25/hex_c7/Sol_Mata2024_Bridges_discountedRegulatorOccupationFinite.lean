-- Prove2me | solution 1 for Mata2024.Bridges.discountedRegulatorOccupationFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:19.877159+00:00
-- url     : https://prove2.me/submissions/3a5ea7cf-3254-4701-b51c-1afaa5f5a650

import Theorems.hex_8e.hex_36.Thm_Mata2024_Bridges_discountStieltjes
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq : 0 < q) (A : ℝ≥0→Ω→ℝ) (G : Ω×ℝ≥0→ℝ) (hmG : Measurable G)
    (h : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) ∧ ∀ t, A t ω = G (ω,t))
    (hf : (∫⁻ ω,discountedIntegral q (fun t => A t ω) ∂P) < ⊤) :
    Integrable (fun z : Ω×ℝ => Real.exp (-q*z.2)*G (z.1,z.2.toNNReal))
      (P.prod (volume.restrict (Ici (0:ℝ)))) := by
  let μ := volume.restrict (Ici (0:ℝ))
  let D (t : ℝ) := Real.exp (-q*t)
  let F (z : Ω×ℝ) := D z.2*G (z.1,z.2.toNNReal)
  let H (z : Ω×ℝ) := ENNReal.ofReal (F z)
  have hmD : Measurable D := Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hmF : Measurable F := (hmD.comp measurable_snd).mul
    (hmG.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
  have hmH : Measurable H := ENNReal.measurable_ofReal.comp hmF
  have hw : ∀ᵐ ω ∂P,
      discountedIntegral q (fun t => A t ω) = ENNReal.ofReal q*(∫⁻ t,H (ω,t) ∂μ) := by
    filter_upwards [h] with ω ho
    have hpath := Mata2024.Bridges.discountStieltjes (fun _ => q) measurable_const (locallyIntegrable_const q)
      q q hq (fun _ => ⟨le_rfl,le_rfl⟩) (fun t => A t ω) ho.1 ho.2.1 ho.2.2.1
    have he (t : ℝ) :
        Real.exp (-(∫ u in (0:ℝ)..t,(fun _ : ℝ => q) u)) = D t := by
      simp [D,intervalIntegral.integral_const,mul_comm,neg_mul]
    simp_rw [he] at hpath
    change discountedIntegral q (fun t => A t ω) = _ at hpath
    have hsec : Measurable (fun t : ℝ => H (ω,t)) := hmH.comp (measurable_const.prodMk measurable_id)
    rw [hpath,← lintegral_const_mul _ hsec]
    apply lintegral_congr
    intro t
    have HH : 0 ≤ A t.toNNReal ω := ho.2.1.trans (ho.1 bot_le)
    change ENNReal.ofReal (q*D t)*ENNReal.ofReal (A t.toNNReal ω) = ENNReal.ofReal q*ENNReal.ofReal (D t*G (ω,t.toNNReal))
    rw [ho.2.2.2,ENNReal.ofReal_mul hq.le,ENNReal.ofReal_mul (Real.exp_nonneg _),mul_assoc]
  have hi : (∫⁻ z,H z ∂P.prod μ) < ⊤ := by
    have HF := hf
    rw [lintegral_congr_ae hw,lintegral_const_mul _ hmH.lintegral_prod_right',
      ← lintegral_prod _ hmH.aemeasurable] at HF
    by_contra! hz
    rw [top_le_iff.mp hz,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq).ne'] at HF
    exact lt_irrefl _ HF
  have ht := integrable_toReal_of_lintegral_ne_top hmH.aemeasurable hi.ne
  apply ht.congr
  have hpos : ∀ᵐ z ∂P.prod μ, 0 ≤ F z := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hmF)).mpr
    filter_upwards [h] with ω ho
    exact Eventually.of_forall (fun t => mul_nonneg (Real.exp_nonneg _)
      (by rw [← ho.2.2.2]; exact ho.2.1.trans (ho.1 bot_le)))
  exact hpos.mono (fun z hz => ENNReal.toReal_ofReal hz)
