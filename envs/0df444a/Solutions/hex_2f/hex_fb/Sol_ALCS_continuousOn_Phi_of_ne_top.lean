-- Prove2me | solution 1 for ALCS.continuousOn_Phi_of_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:25.280138+00:00
-- url     : https://prove2.me/submissions/f303e0cc-c2f9-49bb-b537-eb238008064e

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_64.hex_b7.Def_ALCS_ContinuityFiniteP
public import Theorems.hex_bc.hex_79.Thm_ALCS_tendsto_Phi_right
public import Theorems.hex_2b.hex_41.Thm_ALCS_tendsto_Phi_left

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
theorem _root_.solution [CompleteSpace X] (hp : p ≠ ∞) (u : Lp U p muPlus) :
    ContinuousOn (fun t => S.Φ t u) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro τ hτ ε hε
  rw [Set.mem_Ici] at hτ
  -- right continuity
  obtain ⟨δ₁, hδ₁, hright⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1 (S.tendsto_Phi_right hp u τ hτ) ε hε
  -- left continuity (vacuous at `τ = 0`)
  obtain ⟨δ₂, hδ₂, hleft⟩ : ∃ δ₂ > 0, ∀ h : ℝ, 0 ≤ h → h < δ₂ → h ≤ τ →
      dist (S.Φ (τ - h) u) (S.Φ τ u) < ε := by
    rcases hτ.eq_or_lt with h0 | hpos
    · refine ⟨1, one_pos, fun h hh _ hhτ => ?_⟩
      rw [show τ - h = τ by linarith, dist_self]
      exact hε
    · obtain ⟨δ₂, hδ₂, hl⟩ :=
        Metric.tendsto_nhdsWithin_nhds.1 (S.tendsto_Phi_left hp u τ hpos) ε hε
      refine ⟨δ₂, hδ₂, fun h hh hhδ _ => hl (Set.mem_Ici.2 hh) ?_⟩
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hh]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist => ?_⟩
  rw [Set.mem_Ici] at ht
  rw [Real.dist_eq] at hdist
  show dist (S.Φ t u) (S.Φ τ u) < ε
  rcases le_total τ t with htτ | htτ
  · -- `t = τ + h` with `h = t - τ ≥ 0`
    have hh : 0 ≤ t - τ := sub_nonneg.2 htτ
    have hlt : t - τ < δ₁ :=
      lt_of_lt_of_le (by rwa [abs_of_nonneg hh] at hdist) (min_le_left _ _)
    have h := hright (Set.mem_Ici.2 hh) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hh])
    rwa [show τ + (t - τ) = t by ring] at h
  · -- `t = τ - h` with `h = τ - t ∈ [0, τ]`
    have hh : 0 ≤ τ - t := sub_nonneg.2 htτ
    have hlt : τ - t < δ₂ := by
      have : |t - τ| = τ - t := by rw [abs_sub_comm, abs_of_nonneg hh]
      exact lt_of_lt_of_le (by rwa [this] at hdist) (min_le_right _ _)
    have h := hleft (τ - t) hh hlt (by linarith)
    rwa [show τ - (τ - t) = t by ring] at h
end ALCS
