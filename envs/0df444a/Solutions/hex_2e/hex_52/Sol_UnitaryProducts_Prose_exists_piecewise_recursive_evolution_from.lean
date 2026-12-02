-- Prove2me | solution 1 for UnitaryProducts.Prose.exists_piecewise_recursive_evolution_from
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:42.390174+00:00
-- url     : https://prove2.me/submissions/75e6b79f-5175-438c-927a-df9eff194e37

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Theorems.hex_3d.hex_e2.Thm_UnitaryProducts_Prose_exists_piecewise_recursive_evolution
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H : ℝ → 𝕄} {τ : ℕ → ℝ}
    {G : ℕ → 𝕄} (a : ℝ) (hτ : ∀ j, 0 < τ j) (n : ℕ)
    (hG : ∀ j < n, (G j).IsHermitian)
    (hp : ∀ j < n, ∀ t ∈ Ioo (a + switchTime τ j) (a + switchTime τ (j + 1)),
      H t = G j) :
    ∃ U : ℝ → 𝕄, Continuous U ∧ U a = 1 ∧
      (∀ t, star (U t) * U t = 1) ∧
      U (a + switchTime τ n) = pieceProduct τ G n ∧
      (∀ j < n, ∀ t ∈ Icc (a + switchTime τ j) (a + switchTime τ (j + 1)),
        U t = evol (G j) (t - (a + switchTime τ j)) * U (a + switchTime τ j)) ∧
      (∀ t ∈ Icc a (a + switchTime τ n),
        (∀ j ≤ n, t ≠ a + switchTime τ j) → HasDerivAt U (-I • (H t * U t)) t) := by
  obtain ⟨V, hVc, hV0, hVu, hVn, hrec, hd⟩ :=
    exists_piecewise_recursive_evolution (H := fun t ↦ H (a + t)) hτ n hG
      (fun j hj t ht ↦ hp j hj (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine ⟨fun t ↦ V (t - a), hVc.comp (continuous_id.sub continuous_const), ?_,
    fun t ↦ hVu (t - a), ?_, ?_, ?_⟩
  · simpa only [sub_self] using hV0
  · simpa only [add_sub_cancel_left] using hVn
  · intro j hj t ht
    have ht' : t - a ∈ Icc (switchTime τ j) (switchTime τ (j + 1)) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [add_sub_cancel_left, sub_sub] using hrec j hj (t - a) ht'
  · intro t ht hn
    have ht' : t - a ∈ Icc 0 (switchTime τ n) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hnodes : ∀ j ≤ n, t - a ≠ switchTime τ j := by
      intro j hj he
      exact hn j hj (by linarith)
    have hderiv := (hd (t - a) ht' hnodes).scomp t ((hasDerivAt_id t).sub_const a)
    refine (hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [add_sub_cancel, one_smul]
end UnitaryProducts.Prose
