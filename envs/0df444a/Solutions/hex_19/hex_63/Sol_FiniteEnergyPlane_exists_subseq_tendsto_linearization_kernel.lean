-- Prove2me | solution 1 for FiniteEnergyPlane.exists_subseq_tendsto_linearization_kernel
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T21:23:59.678571+00:00
-- url     : https://prove2.me/submissions/a0118786-0502-4261-881b-ef958d5d6bc9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib
import Theorems.hex_84.hex_83.Thm_JHolomorphic_deriv_dbarJ_add_smul_linear
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_a1.hex_a9.Thm_FiniteEnergyPlane_sobolevNorm_two_le_linearization
import Theorems.hex_36.hex_df.Thm_FiniteEnergyPlane_exists_subseq_tendsto_eLpNorm_linearization_kernel



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem kr_eLpNorm_le_sobolevNorm (k : ℕ) (p : ℝ≥0∞) (U : Set ℂ) (f : ℂ → V 1) :
    eLpNorm f p (volume.restrict U) ≤ DbarRegularity.sobolevNorm k p U f := by
  have h0 : eLpNorm (iteratedFDeriv ℝ 0 f) p (volume.restrict U) = eLpNorm f p (volume.restrict U) :=
    eLpNorm_congr_norm_ae (Eventually.of_forall fun x => by simp)
  rw [← h0]
  unfold DbarRegularity.sobolevNorm
  exact Finset.single_le_sum (f := fun j => eLpNorm (iteratedFDeriv ℝ j f) p (volume.restrict U))
    (fun _ _ => bot_le) (Finset.mem_range.2 (Nat.succ_pos k))

theorem exists_subseq_tendsto_linearization_kernel_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤)
    (ξ g : ℕ → ℂ → V 1) (B : ℝ≥0)
    (hξ : ∀ n, ContDiffOn ℝ ∞ (ξ n) (closedBall 0 1))
    (hξb : ∀ n t, ξ n (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)))
    (hξB : ∀ n, DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ n) ≤ B)
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) (closedBall 0 1))
    (hL : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ n) z) 0 = g n z)
    (hg0 : Tendsto (fun n => DbarRegularity.sobolevNorm 1 p (ball 0 1) (g n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) ∧
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • κ) z) 0 = 0) ∧
      Tendsto (fun n => DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ (φ n) - κ)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := sobolevNorm_two_le_linearization H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ p hp hp'
  have hgL : Tendsto (fun n => eLpNorm (g n) p (volume.restrict (ball 0 1))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg0 (fun _ => bot_le)
      (fun n => kr_eLpNorm_le_sobolevNorm 1 p _ (g n))
  obtain ⟨φ, hφ, κ, hκs, hκb, hκL, hlim⟩ :=
    exists_subseq_tendsto_eLpNorm_linearization_kernel H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ p hp
      hp' ξ g B hξ hξb (fun n => (kr_eLpNorm_le_sobolevNorm 2 p _ (ξ n)).trans (hξB n)) hL hgL
  refine ⟨φ, hφ, κ, hκs, hκb, hκL, ?_⟩
  -- differentiability data
  have hu₀' := hu₀
  obtain ⟨⟨-, hu, hu0, -, -, -⟩, -⟩ := hu₀'
  simp only [Finset.coe_empty, Set.diff_empty] at hu hu0
  obtain ⟨hOo, hJc, -⟩ := (jtilde_isAlmostComplexOn H hH J₀ hJ₀).1
  have hBD : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hnD : ∀ w ∈ ball (0 : ℂ) 1, closedBall (0 : ℂ) 1 ∈ 𝓝 w := fun w hw =>
    mem_of_superset (isOpen_ball.mem_nhds hw) hBD
  have hbound : ∀ n, DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ (φ n) - κ) ≤
      C * (DbarRegularity.sobolevNorm 1 p (ball 0 1) (g (φ n)) +
        eLpNorm (ξ (φ n) - κ) p (volume.restrict (ball 0 1))) := by
    intro n
    refine hC _ _ ((hξ _).sub hκs) (fun t => ?_) (fun z hz => ?_)
    · obtain ⟨a, ha⟩ := hξb (φ n) t
      obtain ⟨b, hb⟩ := hκb t
      exact ⟨a - b, by rw [map_sub, ha, hb]; rfl⟩
    · have hsub : ξ (φ n) - κ = (1 : ℝ) • ξ (φ n) + (-1 : ℝ) • κ := by
        funext w; simp [sub_eq_add_neg]
      rw [hsub, JHolomorphic.deriv_dbarJ_add_smul_linear _ u₀ _ _ z 1 (-1)
        ((hu.contDiffAt (hnD z hz)).differentiableAt (by simp))
        (((hξ _).contDiffAt (hnD z hz)).differentiableAt (by simp))
        ((hκs.contDiffAt (hnD z hz)).differentiableAt (by simp))
        ((hJc.contDiffAt (hOo.mem_nhds (hu0 z (hBD hz)))).differentiableAt (by simp)),
        hL _ z hz, hκL z hz]
      simp
  have hup : Tendsto (fun n => (C : ℝ≥0∞) * (DbarRegularity.sobolevNorm 1 p (ball 0 1) (g (φ n)) +
      eLpNorm (ξ (φ n) - κ) p (volume.restrict (ball 0 1)))) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul ((hg0.comp hφ.tendsto_atTop).add hlim)
      (Or.inr ENNReal.coe_ne_top) (a := (C : ℝ≥0∞))
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le) hbound

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤)
    (ξ g : ℕ → ℂ → V 1) (B : ℝ≥0)
    (hξ : ∀ n, ContDiffOn ℝ ∞ (ξ n) (closedBall 0 1))
    (hξb : ∀ n t, ξ n (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)))
    (hξB : ∀ n, DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ n) ≤ B)
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) (closedBall 0 1))
    (hL : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ n) z) 0 = g n z)
    (hg0 : Tendsto (fun n => DbarRegularity.sobolevNorm 1 p (ball 0 1) (g n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) ∧
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • κ) z) 0 = 0) ∧
      Tendsto (fun n => DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ (φ n) - κ)) atTop (𝓝 0) :=
  exists_subseq_tendsto_linearization_kernel_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ p hp hp' ξ g B hξ hξb hξB hg hL hg0
