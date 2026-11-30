-- Prove2me | solution 1 for ALCS.tendsto_Phi_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:17.354476+00:00
-- url     : https://prove2.me/submissions/e0c7b700-d79f-40c1-bb0f-774985c8c1f4

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_64.hex_b7.Def_ALCS_ContinuityFiniteP
public import Theorems.hex_59.hex_e4.Thm_ALCS_tendsto_Phi_zero
public import Theorems.hex_48.hex_77.Thm_ALCS_concat_shiftLeft
public import Theorems.hex_8e.hex_0a.Thm_ALCS_norm_Phi_mono
public import Theorems.hex_bb.hex_2b.Thm_ALCS_tendsto_norm_shiftLeft_sub
public import Theorems.hex_92.hex_a8.Thm_C0Semigroup_exists_exp_bound


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : ALCS 𝕜 X U p)
namespace ALCS
theorem _root_.solution [CompleteSpace X] (hp : p ≠ ∞) (u : Lp U p muPlus)
    (τ : ℝ) (hτ : 0 < τ) :
    Tendsto (fun h => S.Φ (τ - h) u) (𝓝[≥] 0) (𝓝 (S.Φ τ u)) := by
  -- a bound `K` for `‖T s‖` on `[0, τ]`
  obtain ⟨K, hK⟩ : ∃ K, ∀ s, 0 ≤ s → s ≤ τ → ‖S.T s‖ ≤ K := by
    obtain ⟨ω, hω, M, hM, hexp⟩ := S.toC0Semigroup.exists_exp_bound
    refine ⟨M * Real.exp (ω * τ), fun s hs hsτ => (hexp s hs).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsτ hω)) (by linarith)
  -- the key estimate
  have hest : ∀ h, 0 ≤ h → h ≤ τ →
      ‖S.Φ (τ - h) u - S.Φ τ u‖ ≤ K * ‖S.Φ h u‖ + ‖S.Φ τ‖ * ‖shiftLeft h u - u‖ := by
    intro h hh hhτ
    have hcomp := S.composition h (τ - h) hh (by linarith) u (shiftLeft h u) u
      (concat_shiftLeft h hh u)
    rw [show h + (τ - h) = τ by ring] at hcomp
    have hid : S.Φ (τ - h) u - S.Φ τ u =
        -(S.T (τ - h) (S.Φ h u) + S.Φ (τ - h) (shiftLeft h u - u)) := by
      rw [hcomp, map_sub]
      abel
    rw [hid, norm_neg]
    calc
      _ ≤ ‖S.T (τ - h) (S.Φ h u)‖ + ‖S.Φ (τ - h) (shiftLeft h u - u)‖ := norm_add_le _ _
      _ ≤ K * ‖S.Φ h u‖ + ‖S.Φ τ‖ * ‖shiftLeft h u - u‖ := by
        apply add_le_add
        · exact ((S.T (τ - h)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hK _ (by linarith) (by linarith)) (norm_nonneg _))
        · exact ((S.Φ (τ - h)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (S.norm_Phi_mono (by linarith) (by linarith))
              (norm_nonneg _))
  -- both terms of the bound tend to zero
  have h1 : Tendsto (fun h => ‖S.Φ h u‖) (𝓝[≥] 0) (𝓝 0) := by
    simpa using (S.tendsto_Phi_zero hp u).norm
  have h2 : Tendsto (fun h => ‖shiftLeft h u - u‖) (𝓝[≥] 0) (𝓝 0) :=
    (tendsto_norm_shiftLeft_sub hp u).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun h => K * ‖S.Φ h u‖ + ‖S.Φ τ‖ * ‖shiftLeft h u - u‖)
      (𝓝[≥] 0) (𝓝 0) := by
    simpa using (h1.const_mul K).add (h2.const_mul ‖S.Φ τ‖)
  have hev : ∀ᶠ h in 𝓝[≥] (0 : ℝ),
      ‖S.Φ (τ - h) u - S.Φ τ u‖ ≤ K * ‖S.Φ h u‖ + ‖S.Φ τ‖ * ‖shiftLeft h u - u‖ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_le_nhds hτ).filter_mono nhdsWithin_le_nhds] with h hh hhτ
    exact hest h hh hhτ
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hev hlim)
end ALCS
