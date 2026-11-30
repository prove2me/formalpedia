-- Prove2me | solution 1 for GlobalTheory.eulerOp_injective_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:31:54.979947+00:00
-- url     : https://prove2.me/submissions/978016c7-8b00-42cb-8195-85cd6b92392e

import Mathlib
import Definitions.hex_90.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableFinprodOfFiniteSupportEulerSumStatement
import Definitions.hex_01.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdOneSubBoundedBelowOfSummableStatement
import Definitions.hex_ca.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerOperatorInjectiveEigenvector
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_eulerOp_Zbound
import Theorems.hex_c3.hex_cb.Thm_GlobalTheory_eulerOp_rec
import Theorems.hex_51.hex_8e.Thm_GlobalTheory_eulerOp_normSummable
import Theorems.hex_21.hex_01.Thm_GlobalTheory_T_prod_one_sub_bounded_below_of_summable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (ι : Type) [DecidableEq ι] (X : ι → Type) (x0 : ∀ v, X v) (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] (a : ∀ v, X v → ℂ) (s : ι → ℝ) (B : (∀ v, X v) → (H →L[ℂ] H)) (Z : ι → (H →L[ℂ] H)), (∀ v, a v (x0 v) = 1) → Summable s → (∀ v, s v < 1) → (∀ v (C : Finset (X v)), x0 v ∉ C → ∑ x ∈ C, ‖a v x‖ ≤ s v) → (∀ f, ‖B f‖ ≤ 1) → B x0 = 1 → (∀ v (f : ∀ v, X v), {w | f w ≠ x0 w}.Finite → f v = x0 v → HasSum (fun x => a v x • B (Function.update f v x)) (B f * Z v)) → ∃ W : H →L[ℂ] H, HasSum (fun f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} => (∏ᶠ v, a v (f.1 v)) • B f.1) W ∧ Function.Injective W ∧ ∀ (y : H) (z : ι → ℂ), (∀ v, Z v y = z v • y) → W y = (∏' v, z v) • y := by
  intro ι _ X x0 H _ _ _ a s B Z ha0 hs hs1 hC hB hB0 hZ
  let t : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} → (H →L[ℂ] H) := fun f => (∏ᶠ v, a v (f.1 v)) • B f.1
  have hnorm : Summable (fun f => ‖t f‖) := eulerOp_normSummable ι X x0 H a s B ha0 hs hC hB
  have hsum : Summable t := hnorm.of_norm
  let A : Finset ι → Set {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} := fun S => {f | ∀ w ∉ S, f.1 w = x0 w}
  let WS : Finset ι → (H →L[ℂ] H) := fun S => ∑' f : A S, t f
  have hs0 : ∀ v, 0 ≤ s v := fun v => by simpa using hC v ∅ (by simp)
  have hZb := eulerOp_Zbound ι X x0 H a s B Z ha0 hC hB hB0 hZ
  have hrec : ∀ S v, v ∉ S → WS (insert v S) = WS S * Z v := fun S v hv =>
    (eulerOp_rec ι X x0 H a s B Z ha0 hZ hsum S v hv).tsum_eq
  have hbase : WS ∅ = 1 := by
    let f0 : A ∅ := ⟨⟨x0, by simp⟩, fun w _ => rfl⟩
    have hf0 : ∀ b : A ∅, b = f0 := fun b =>
      Subtype.ext (Subtype.ext (funext fun w => b.2 w (by simp)))
    show ∑' f : A ∅, t f = 1
    rw [tsum_eq_single f0 (fun b hb => absurd (hf0 b) hb)]
    simp [t, f0, ha0, hB0]
  have hlim : Tendsto WS atTop (𝓝 (∑' f, t f)) := by
    have e : WS = fun S => ∑' f, (A S).indicator t f := by
      funext S; exact tsum_subtype (A S) t
    rw [e]
    refine tendsto_tsum_of_dominated_convergence hnorm (fun f => ?_)
      (Eventually.of_forall fun S f => norm_indicator_le_norm_self _ _)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop f.2.toFinset] with S hS
    have hm : f ∈ A S := by
      intro w hw
      by_contra h
      exact hw (hS (by simpa using h))
    exact (Set.indicator_of_mem hm t).symm
  obtain ⟨δ, hδ, hδS⟩ := GlobalTheory.T.prod_one_sub_bounded_below_of_summable ι s hs0 hs1 hs
  have hlow : ∀ S : Finset ι, ∀ y, (∏ v ∈ S, (1 - s v)) * ‖y‖ ≤ ‖WS S y‖ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro y; simp [hbase]
    | insert v S hv ih =>
      intro y
      rw [hrec S v hv, Finset.prod_insert hv, ContinuousLinearMap.mul_apply]
      have h1 : ‖(Z v - 1) y‖ ≤ s v * ‖y‖ :=
        ((Z v - 1).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hZb v) (norm_nonneg _))
      have h2 : ‖y‖ ≤ ‖Z v y‖ + ‖(Z v - 1) y‖ := by
        calc ‖y‖ = ‖Z v y - (Z v - 1) y‖ := by simp
          _ ≤ _ := norm_sub_le _ _
      have hZy : (1 - s v) * ‖y‖ ≤ ‖Z v y‖ := by nlinarith
      have hP : 0 ≤ ∏ v ∈ S, (1 - s v) := Finset.prod_nonneg fun w _ => by linarith [hs1 w]
      calc (1 - s v) * (∏ v ∈ S, (1 - s v)) * ‖y‖ = (∏ v ∈ S, (1 - s v)) * ((1 - s v) * ‖y‖) := by ring
        _ ≤ (∏ v ∈ S, (1 - s v)) * ‖Z v y‖ := mul_le_mul_of_nonneg_left hZy hP
        _ ≤ _ := ih _
  have heig : ∀ S : Finset ι, ∀ y (z : ι → ℂ), (∀ v, Z v y = z v • y) → WS S y = (∏ v ∈ S, z v) • y := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro y z _; simp [hbase]
    | insert v S hv ih =>
      intro y z hyz
      rw [hrec S v hv, ContinuousLinearMap.mul_apply, hyz v, map_smul, ih y z hyz, Finset.prod_insert hv, smul_smul]
  have hWy : ∀ y, Tendsto (fun S => WS S y) atTop (𝓝 ((∑' f, t f) y)) := fun y =>
    ((ContinuousLinearMap.apply ℂ H y).continuous.tendsto _).comp hlim
  have hlowW : ∀ y, δ * ‖y‖ ≤ ‖(∑' f, t f) y‖ := fun y =>
    ge_of_tendsto (hWy y).norm (Eventually.of_forall fun S =>
      (mul_le_mul_of_nonneg_right (hδS S) (norm_nonneg y)).trans (hlow S y))
  refine ⟨∑' f, t f, hsum.hasSum, ?_, ?_⟩
  · intro y1 y2 h
    have h1 := hlowW (y1 - y2)
    rw [map_sub, h, sub_self, norm_zero] at h1
    have h2 : ‖y1 - y2‖ ≤ 0 := le_of_mul_le_mul_left (by rw [mul_zero]; exact h1) hδ
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  · intro y z hyz
    by_cases hy : y = 0
    · subst hy; simp
    obtain ⟨φ, -, hφ⟩ := exists_dual_vector ℂ y (norm_ne_zero_iff.mpr hy)
    have h1 : Tendsto (fun S => (∏ v ∈ S, z v) • y) atTop (𝓝 ((∑' f, t f) y)) :=
      Tendsto.congr (fun S => heig S y z hyz) (hWy y)
    have h2 : Tendsto (fun S => φ ((∏ v ∈ S, z v) • y)) atTop (𝓝 (φ ((∑' f, t f) y))) :=
      (φ.continuous.tendsto _).comp h1
    simp only [map_smul, hφ, smul_eq_mul] at h2
    have hy' : ((‖y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hy
    have h3 : Tendsto (fun S => ∏ v ∈ S, z v) atTop (𝓝 (φ ((∑' f, t f) y) / ‖y‖)) := by
      refine (h2.div_const ((‖y‖ : ℂ))).congr (fun S => ?_)
      exact mul_div_cancel_right₀ _ hy'
    have hP : HasProd z (φ ((∑' f, t f) y) / ‖y‖) := h3
    rw [hP.tprod_eq]
    exact tendsto_nhds_unique h1 (h3.smul_const y)
end GlobalTheory
