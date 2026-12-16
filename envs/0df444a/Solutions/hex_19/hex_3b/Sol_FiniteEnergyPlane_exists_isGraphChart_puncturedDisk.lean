-- Prove2me | solution 1 for FiniteEnergyPlane.exists_isGraphChart_puncturedDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-15T22:58:37.90923+00:00
-- url     : https://prove2.me/submissions/1d54f4dc-11c4-4e1a-8c13-11f6b6b52bf9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Mathlib
import Theorems.hex_1c.hex_de.Thm_FiniteEnergyPlane_exists_hasExpAsymptoticsEnd_cylEndAt_of_isNondegenerateEnd
import Theorems.hex_df.hex_b0.Thm_FiniteEnergyPlane_exists_isGraphChart_of_hasExpAsymptoticsEnd



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff NNReal Real

theorem exists_isGraphChart_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ (c : ℝ) (Φ : ℂ × ℂ → V 1), IsGraphChart H e ρ Γ₀ u₀ c Φ := by
  refine exists_isGraphChart_of_hasExpAsymptoticsEnd H hH e ρ he z₀ hz₀ (J p₀) (hcomp p₀ hp₀)
    Γ₀ u₀ hΓ₀ hu₀ hemb₀ ?_
  obtain ⟨hΓsub, hsm, hne, hhol, hE, -⟩ := hu₀
  intro w hw
  obtain ⟨Q, -, hnd⟩ := hend₀ w hw
  have hopen : IsOpen (ball (0 : ℂ) 1 ∩ ((↑(Γ₀.erase w) : Set ℂ))ᶜ) :=
    isOpen_ball.inter (Γ₀.erase w).finite_toSet.isClosed.isOpen_compl
  have hmem : w ∈ ball (0 : ℂ) 1 ∩ ((↑(Γ₀.erase w) : Set ℂ))ᶜ :=
    ⟨hΓsub hw, by simp⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen w hmem
  have hsub : ball w r \ {w} ⊆ ball 0 1 \ (Γ₀ : Set ℂ) := by
    rintro y ⟨hy, hyw⟩
    obtain ⟨hy1, hy2⟩ := hball hy
    refine ⟨hy1, fun hyΓ => hy2 ?_⟩
    simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff] at hyΓ hyw ⊢
    exact ⟨hyΓ, hyw⟩
  have hsub' : ball w r \ {w} ⊆ closedBall 0 1 \ (Γ₀ : Set ℂ) :=
    hsub.trans (Set.diff_subset_diff_left ball_subset_closedBall)
  have hfe : IsFiniteEnergyCurve H (J p₀) (ball w r \ {w}) u₀ :=
    ⟨hsm.mono hsub', fun y hy => hne y (hsub' hy), fun y hy => hhol y (hsub hy),
      lt_of_le_of_lt (iSup₂_mono fun _ _ => lintegral_mono_set hsub) hE⟩
  obtain ⟨b, hb, hexp⟩ := exists_hasExpAsymptoticsEnd_cylEndAt_of_isNondegenerateEnd H hH (J p₀)
    (hcomp p₀ hp₀) u₀ w r hr hfe Q (-1) (Or.inr rfl) hnd
  exact ⟨Q, b, hb, hexp⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ (c : ℝ) (Φ : ℂ × ℂ → V 1), IsGraphChart H e ρ Γ₀ u₀ c Φ :=
  exists_isGraphChart_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
