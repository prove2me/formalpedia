-- Prove2me | solution 1 for Noba2021.Bridges.measurableCadlagLeftEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:36:12.338201+00:00
-- url     : https://prove2.me/submissions/6851b861-ca54-4ab4-9a17-f6289c9a009c

import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution :
    ∃ V : (ℝ≥0 → ℝ) × ℝ≥0 → ℝ, Measurable V ∧
      ∀ p : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        ∀ t : ℝ≥0, 0<t → ∀ l : ℝ, Tendsto p (𝓝[<] t) (𝓝 l) → V (p,t)=l := by
  obtain ⟨E,hE,hEval⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  let r (n : ℕ) (s : ℝ≥0) : ℝ≥0 := s-s/((n:ℝ≥0)+1)
  have hr (n : ℕ) : Measurable (r n) := by unfold r; fun_prop
  let g (n : ℕ) (p : (ℝ≥0 → ℝ) × ℝ≥0) : EReal :=
    (E (p.1,r n p.2):EReal)
  have hg (n : ℕ) : Measurable (g n) := measurable_coe_real_ereal.comp
    (hE.comp (measurable_fst.prodMk ((hr n).comp measurable_snd)))
  let V (p : (ℝ≥0 → ℝ) × ℝ≥0) := (limsup (fun n => g n p) atTop).toReal
  refine ⟨V,measurable_ereal_toReal.comp (Measurable.limsup hg),?_⟩
  intro p hp t ht l hL
  have he (n : ℕ) : (r n t:ℝ) = (t:ℝ)-(t:ℝ)/((n:ℝ)+1) := by
    have hh : t/((n:ℝ≥0)+1)≤t := by
      exact div_le_self (show (0:ℝ≥0)≤t from bot_le) (by exact le_add_of_nonneg_left bot_le)
    simp [r,NNReal.coe_sub hh]
  have hC : Tendsto (fun n => r n t) atTop (𝓝 t) := by
    apply NNReal.tendsto_coe.mp
    simp_rw [he]
    have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t:ℝ)
    have H' := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (t:ℝ)) atTop (𝓝 (t:ℝ))).sub H
    simpa [div_eq_mul_inv] using H'
  have hr' : Tendsto (fun n => r n t) atTop (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hC,Eventually.of_forall (fun n => ?_)⟩
    change r n t<t
    have hT : (0:ℝ)<(t:ℝ) := by exact_mod_cast ht
    exact_mod_cast (show (r n t:ℝ)<(t:ℝ) by
      rw [he]; exact sub_lt_self _ (div_pos hT (by positivity)))
  have H := continuous_coe_real_ereal.continuousAt.tendsto.comp (hL.comp hr')
  have hG : Tendsto (fun n => g n (p,t)) atTop (𝓝 (l:EReal)) := by
    simpa only [g,hEval p hp, Function.comp_def] using H
  change (limsup (fun n => g n (p,t)) atTop).toReal=l
  rw [hG.limsup_eq,EReal.toReal_coe]
