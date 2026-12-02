-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_band_log_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:37:50.929618+00:00
-- url     : https://prove2.me/submissions/9fa6fd20-33c2-4231-8360-f3aaefa92341

module
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_94.hex_4d.Def_UnitaryProducts_Prose_WalkBandTransfer
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Theorems.hex_21.hex_51.Thm_UnitaryProducts_PaperProof_walk_band_arc
public import Theorems.hex_28.hex_72.Thm_UnitaryProducts_PaperProof_lem_walk_log
public import Theorems.hex_4a.hex_8b.Thm_UnitaryProducts_PaperProof_walk_band_family_iff
public import Theorems.hex_12.hex_25.Thm_UnitaryProducts_PaperProof_walk_band_gap_eq
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
namespace UnitaryProducts.PaperProof
theorem _root_.solution (W : ℝ → 𝕄) (α β : ℝ → ℝ) (ϑ : ℝ)
    (hu : (walk W 1).1) (hc : ContDiffOn ℝ 2 W K)
    (horder : ∀ s ∈ K, α s < β s ∧ β s < α s + 2 * π)
    (hband : spectralWindowFamily true W α β)
    (hgc : ContinuousOn (fun s ↦ spectralWindowGap true (W s) (α s) (β s)) K)
    (hϑ : 0 < ϑ) (hϑg : ∀ s ∈ K, ϑ ≤ spectralWindowGap true (W s) (α s) (β s)) :
    ∃ H : ℝ → 𝕄, ∃ hH : ∀ s ∈ K, (H s).IsHermitian,
      ContDiffOn ℝ 2 H K ∧
      (∀ s ∈ K, evol (H s) 1 = W s) ∧
      (∀ s ∈ K, ∀ x ∈ spectrum ℝ (H s), x ∈ Ioo (α s) (α s + 2 * π)) ∧
      (∀ s (hs : s ∈ K), ∀ i j,
        |(hH s hs).eigenvalues i - (hH s hs).eigenvalues j| ≤ 2 * π - ϑ) ∧
      (∀ s (hs : s ∈ K), ∀ i j,
        (hH s hs).eigenvalues i ∈ Ioo (α s) (β s) →
        (hH s hs).eigenvalues j ∉ Ioo (α s) (β s) →
        spectralWindowGap true (W s) (α s) (β s) ≤
          |(hH s hs).eigenvalues i - (hH s hs).eigenvalues j|) := by
  have hband' : circularBand W α β := (walk_band_family_iff W α β hu horder).2 hband
  have hgc' : ContinuousOn (fun s ↦ circularGap (W s) (α s) (β s)) K :=
    hgc.congr (fun s hs ↦ (walk_band_gap_eq W α β hband' hu hs).symm)
  have hϑg' : ∀ s ∈ K, ϑ ≤ circularGap (W s) (α s) (β s) := by
    intro s hs
    simpa only [walk_band_gap_eq W α β hband' hu hs] using hϑg s hs
  obtain ⟨a, ha, harc, htransfer⟩ := walk_band_arc W α β ϑ hu hc hband' hgc' hϑ hϑg'
  have hw0 : 0 ≤ 2 * π - ϑ := by
    obtain ⟨z, hz⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (W 0)
    obtain ⟨θ, hθ, _⟩ := harc 0 (by norm_num) z hz
    linarith [hθ.1, hθ.2]
  obtain ⟨H, hH, hlog, _, hC, _⟩ :=
    lem_walk_log a (2 * π - ϑ) hw0 (by linarith) W ha hu harc hc
  have hbandH := htransfer H hH fun s hs ↦ ⟨(hlog s hs).2, (hlog s hs).1⟩
  refine ⟨H, hH, hC, fun s hs ↦ (hlog s hs).2,
    fun s hs ↦ (hbandH s hs).1, ?_, ?_⟩
  · intro s hs i j
    have hi := (hlog s hs).1 i
    have hj := (hlog s hs).1 j
    exact abs_le.mpr ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩
  · intro s hs i j hi hj
    rw [walk_band_gap_eq W α β hband' hu hs]
    exact (hbandH s hs).2.2.2.1 i j hi hj
end UnitaryProducts.PaperProof
