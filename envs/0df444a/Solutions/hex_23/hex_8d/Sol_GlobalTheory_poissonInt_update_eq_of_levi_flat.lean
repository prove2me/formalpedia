-- Prove2me | solution 1 for GlobalTheory.poissonInt_update_eq_of_levi_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:17:04.704539+00:00
-- url     : https://prove2.me/submissions/2fedb05b-fb00-444d-95ad-d2fdbeaea0f9

import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPoissonPuncturedDiscStatement
import Definitions.hex_01.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicLogGrowthExtension
import Theorems.hex_50.hex_60.Thm_GlobalTheory_fderiv_fderiv_comp_affine_of_contDiffOn
import Theorems.hex_3b.hex_96.Thm_GlobalTheory_T_harmonic_poisson_punctured_disc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (e : ℕ) (S : Finset (Fin e)) (i : Fin e) (c : Fin e → ℂ) (R r : ℝ) (f : (Fin e → ℂ) → ℝ), 0 < r → r < R → R ≤ 1 → c i = 0 → i ∉ S → ContDiffOn ℝ ∞ f {z | z ∈ Metric.ball c R ∧ ∀ k ∈ insert i S, z k ≠ 0} → (∀ z ∈ Metric.ball c R, (∀ k ∈ insert i S, z k ≠ 0) → ∀ w, levi f z w = 0) → (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z ∈ Metric.ball c R, (∀ k ∈ insert i S, z k ≠ 0) → |f z| ≤ K - ε * ∑ k ∈ insert i S, Real.log ‖z k‖) → ∀ z ∈ Metric.ball c r, (∀ k ∈ S, z k ≠ 0) → z i ≠ 0 → ReciprocityTheory.AnForm.A.poissonInt (fun ζ => f (Function.update z i ζ)) r (z i) = f z := by
  intro e S i c R r f hr hrR hR1 hci hiS hf hlevi hgrow z hz hzS hzi
  set U : Set (Fin e → ℂ) := {z | z ∈ Metric.ball c R ∧ ∀ k ∈ insert i S, z k ≠ 0} with hUdef
  have hUo : IsOpen U := by
    have hU' : U = Metric.ball c R ∩ ⋂ k ∈ insert i S, {z : Fin e → ℂ | z k ≠ 0} := by
      ext y; simp [U]
    rw [hU']
    exact isOpen_ball.inter (isOpen_biInter_finset fun k _ =>
      isOpen_compl_singleton.preimage (continuous_apply k))
  let L : ℂ →L[ℝ] (Fin e → ℂ) := ContinuousLinearMap.single ℝ (fun _ : Fin e => ℂ) i
  set a : Fin e → ℂ := Function.update z i 0 with ha
  have hA : ∀ ζ, Function.update z i ζ = a + L ζ := by
    intro ζ; funext k
    by_cases hk : k = i
    · rw [hk]; simp [a, L]
    · simp [a, L, hk]
  have hmem : ∀ ζ : ℂ, ‖ζ‖ < R → ζ ≠ 0 → a + L ζ ∈ U := by
    intro ζ hζR hζ0
    rw [← hA]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff (by linarith)]
      intro k
      by_cases hk : k = i
      · rw [hk]; simpa [hci] using hζR
      · rw [Function.update_of_ne hk]
        exact (dist_le_pi_dist z c k).trans_lt ((Metric.mem_ball.1 hz).trans hrR)
    · intro k hk
      rcases Finset.mem_insert.1 hk with hk | hk
      · rw [hk]; simpa using hζ0
      · have hki : k ≠ i := fun h => hiS (h ▸ hk)
        rw [Function.update_of_ne hki]; exact hzS k hk
  have hnorm : ∀ ζ ∈ Metric.closedBall (0 : ℂ) r, ‖ζ‖ < R := by
    intro ζ hζ
    have := Metric.mem_closedBall.1 hζ
    rw [dist_zero_right] at this; linarith
  set h : ℂ → ℝ := fun ζ => f (Function.update z i ζ) with hhdef
  have hh' : h = fun y => f (a + L y) := by funext y; simp only [h, hA]
  have hV : IsOpen {y : ℂ | a + L y ∈ U} := hUo.preimage (by fun_prop)
  have hharm : InnerProductSpace.HarmonicOnNhd h (Metric.closedBall 0 r \ {0}) := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := hζ.2
    have hm := hmem ζ (hnorm ζ hζ.1) hζ0
    rw [hh']
    refine ⟨?_, ?_⟩
    · have h1 : ContDiffAt ℝ 2 f (a + L ζ) :=
        (hf.contDiffAt (hUo.mem_nhds hm)).of_le (by first | exact WithTop.coe_le_coe.2 le_top | decide | exact_mod_cast le_top)
      exact h1.comp ζ (by fun_prop)
    · filter_upwards [hV.mem_nhds hm] with y hy
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      simp only [iteratedFDeriv_two_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      rw [fderiv_fderiv_comp_affine_of_contDiffOn f a L U hUo hf y hy,
        fderiv_fderiv_comp_affine_of_contDiffOn f a L U hUo hf y hy]
      have hl := hlevi (a + L y) hy.1 hy.2 (L 1)
      have hLI : L Complex.I = Complex.I • L 1 := by
        funext k; by_cases hk : k = i <;> simp [L, hk]
      rw [hLI]; unfold levi at hl; linarith
  have hgrow' : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ ζ ∈ Metric.closedBall (0 : ℂ) r, ζ ≠ 0 →
      |h ζ| ≤ K - ε * Real.log ‖ζ‖ := by
    intro ε hε
    obtain ⟨K, hK⟩ := hgrow ε hε
    refine ⟨K - ε * ∑ k ∈ S, Real.log ‖z k‖, fun ζ hζ hζ0 => ?_⟩
    have hm := hmem ζ (hnorm ζ hζ) hζ0
    rw [← hA] at hm
    have hb := hK _ hm.1 hm.2
    rw [Finset.sum_insert hiS, Function.update_self] at hb
    have hs : ∑ k ∈ S, Real.log ‖Function.update z i ζ k‖ = ∑ k ∈ S, Real.log ‖z k‖ :=
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (fun hki : k = i => hiS (hki ▸ hk))]
    rw [hs, mul_add] at hb
    simp only [h]; linarith
  have hw : z i ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball]
    have := (dist_le_pi_dist z c i).trans_lt (Metric.mem_ball.1 hz)
    rwa [hci] at this
  have key := GlobalTheory.T.harmonic_poisson_punctured_disc r h hr (hrR.le.trans hR1) hharm hgrow' (z i) hw hzi
  rw [← key]
  simp [h]
end GlobalTheory
