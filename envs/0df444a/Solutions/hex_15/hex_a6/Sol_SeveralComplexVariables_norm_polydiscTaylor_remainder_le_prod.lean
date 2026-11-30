-- Prove2me | solution 1 for SeveralComplexVariables.norm_polydiscTaylor_remainder_le_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:42:11.746825+00:00
-- url     : https://prove2.me/submissions/047dae8c-4ebb-47a7-bb95-46cb0bf954e4

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
public import Theorems.hex_3d.hex_7e.Thm_SeveralComplexVariables_norm_polydiscTaylor_remainder_le
public import Theorems.hex_4e.hex_a7.Thm_SeveralComplexVariables_hasSum_pi_geometric


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {f : (Fin d → ℂ) → E} {c h : Fin d → ℂ}
    {R s : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i)
    (hs : ∀ i, 0 ≤ s i) (hsR : ∀ i, s i < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i))
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M)
    (hh : ∀ i, ‖h i‖ ≤ s i) (t : Finset (Fin d → ℕ)) :
    ‖f (c + h) - ∑ m ∈ t, (∏ i, h i ^ m i) • polydiscCauchyCoeffWithRadii f c R m‖ ≤
      M * ((∏ i, (1 - s i / R i)⁻¹) - ∑ m ∈ t, ∏ i, (s i / R i) ^ m i) := by
  have hq : ∀ i, ‖s i / R i‖ < 1 := by
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hs i) (hR i).le), div_lt_one (hR i)]
    exact hsR i
  have ha := (hasSum_pi_geometric (fun i => s i / R i) hq).mul_left M
  have ht := ha.summable.sum_add_tsum_subtype_compl t
  rw [ha.tsum_eq, ← Finset.mul_sum] at ht
  have heq : (∑' m : {m : Fin d → ℕ // m ∉ t}, M * ∏ i, (s i / R i) ^ m.val i) =
      M * ((∏ i, (1 - s i / R i)⁻¹) - ∑ m ∈ t, ∏ i, (s i / R i) ^ m i) := by
    linarith
  exact (norm_polydiscTaylor_remainder_le hR hs hsR hfc hfa hM hh t).trans_eq heq
end SeveralComplexVariables
