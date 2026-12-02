-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_band_arc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:36:51.771182+00:00
-- url     : https://prove2.me/submissions/121f386a-5cd0-4ad6-8e48-edcb2175ea3d

module
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_94.hex_4d.Def_UnitaryProducts_Prose_WalkBandTransfer
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Theorems.hex_1c.hex_cf.Thm_UnitaryProducts_PaperProof_walk_bands_principal_logarithm
public import Theorems.hex_6d.hex_d9.Thm_UnitaryProducts_PaperProof_cut_log_continuous_principal
public import Theorems.hex_5a.hex_d9.Thm_UnitaryProducts_PaperProof_cut_log_band
public import Theorems.hex_28.hex_72.Thm_UnitaryProducts_PaperProof_lem_walk_log
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_da.hex_b3.Thm_UnitaryProducts_Paper_trackedCircularBand_circularGap
public import Theorems.hex_60.hex_bd.Thm_UnitaryProducts_Prose_extreme_pair_width
public import Theorems.hex_ee.hex_6a.Thm_UnitaryProducts_Prose_isGreatest_spectralTop
public import Theorems.hex_f3.hex_6e.Thm_UnitaryProducts_continuous_spectralBottom
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_04.hex_4f.Thm_UnitaryProducts_isLeast_spectralBottom
public import Theorems.hex_93.hex_2b.Thm_UnitaryProducts_spectrum_evol_image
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
    (hband : circularBand W α β)
    (hgc : ContinuousOn (fun s ↦ circularGap (W s) (α s) (β s)) K)
    (hϑ : 0 < ϑ) (hϑg : ∀ s ∈ K, ϑ ≤ circularGap (W s) (α s) (β s)) :
    ∃ a : ℝ → ℝ, ContinuousOn a K ∧
      (∀ s ∈ K, ∀ z ∈ spectrum ℂ (W s),
        ∃ θ ∈ Icc (a s) (a s + (2 * π - ϑ)), z = Complex.exp (-I * (θ : ℂ))) ∧
      ∀ (H : ℝ → 𝕄) (hH : ∀ s ∈ K, (H s).IsHermitian),
        (∀ s (hs : s ∈ K), evol (H s) 1 = W s ∧
          ∀ i, (hH s hs).eigenvalues i ∈ Icc (a s) (a s + (2 * π - ϑ))) →
        ∀ s (hs : s ∈ K),
          (∀ x ∈ spectrum ℝ (H s), x ∈ Ioo (α s) (α s + 2 * π)) ∧
          α s ∉ spectrum ℝ (H s) ∧ β s ∉ spectrum ℝ (H s) ∧
          (∀ i j, (hH s hs).eigenvalues i ∈ Ioo (α s) (β s) →
            (hH s hs).eigenvalues j ∉ Ioo (α s) (β s) →
            circularGap (W s) (α s) (β s) ≤
              |(hH s hs).eigenvalues i - (hH s hs).eigenvalues j|) ∧
          (∀ i, (hH s hs).eigenvalues i ∈ Ioo (α s) (β s) ↔
            ∃ θ ∈ Ioo (α s) (β s), Complex.exp (-I * (θ : ℂ)) =
              Complex.exp (-I * ((hH s hs).eigenvalues i : ℂ))) := by
  classical
  have ht := trackedCircularBand_circularGap W α β hband hgc
    (fun s hs ↦ hϑ.trans_le (hϑg s hs))
  obtain ⟨ha, _, _, hb⟩ := ht
  have hex : ∀ s : ℝ, ∃ G : 𝕄, ∃ hG : G.IsHermitian, s ∈ K →
      (∀ i, hG.eigenvalues i ∈ Ioo (α s) (α s + 2 * π)) ∧ evol G 1 = W s := by
    intro s
    by_cases hs : s ∈ K
    · obtain ⟨hG, hwin, he⟩ := walk_bands_principal_logarithm
        (W s) (α s) (hu s hs) (hb s hs).2.2.2.1
      exact ⟨_, hG, fun _ ↦ ⟨hwin, he⟩⟩
    · exact ⟨0, Matrix.isHermitian_zero, fun h ↦ (hs h).elim⟩
  choose G hG hGe using hex
  have hopen : ∀ s ∈ K, ∀ x ∈ spectrum ℝ (G s), x ∈ Ioo (α s) (α s + 2 * π) := by
    intro s hs
    rw [(hG s).spectrum_real_eq_range_eigenvalues]
    rintro x ⟨i, rfl⟩
    exact (hGe s hs).1 i
  have hGc := cut_log_continuous_principal W G α hc.continuousOn ha
    (fun s _ ↦ hG s) (fun s hs ↦ (hGe s hs).2) hopen
  -- Establish the arc correspondence once, before selecting the extreme pair.
  have hGband (s : ℝ) (hs : s ∈ K) :=
    cut_log_band (hG s) (hGe s hs).2 (hopen s hs)
      (hb s hs).2.2.1 (hb s hs).2.2.2.2.1
  let a : ℝ → ℝ := fun s ↦ spectralBottom (G s)
  have hac : ContinuousOn a K := continuous_spectralBottom.comp_continuousOn hGc
  have hwin : ∀ s (hs : s ∈ K), ∀ i,
      (hG s).eigenvalues i ∈ Icc (a s) (a s + (2 * π - ϑ)) := by
    intro s hs i
    obtain ⟨_, _, hβ2, _, _, hB, hC, _⟩ := hb s hs
    have hw := extreme_pair_width (hG s) (hGe s hs).2 (hopen s hs) hβ2 hB hC (hϑg s hs)
    have hm := (hG s).eigenvalues_mem_spectrum_real i
    refine ⟨(isLeast_spectralBottom (hG s)).2 hm, ?_⟩
    have hi := (isGreatest_spectralTop (hG s)).2 hm
    dsimp only [a]
    linarith [hw.1, hw.2]
  have harc : ∀ s ∈ K, ∀ z ∈ spectrum ℂ (W s),
      ∃ θ ∈ Icc (a s) (a s + (2 * π - ϑ)), z = Complex.exp (-I * (θ : ℂ)) := by
    intro s hs z hz
    rw [← (hGe s hs).2, spectrum_evol_image (hG s)] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [(hG s).spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨_, hwin s hs i, rfl⟩
  obtain ⟨L, hL, hLe, huniq, _, _⟩ := lem_walk_log a (2 * π - ϑ)
    (by
      have hi := hwin 0 (by norm_num) 0
      linarith [hi.1, hi.2]) (by linarith) W hac hu harc hc
  refine ⟨a, hac, harc, ?_⟩
  intro H hH hlog s hs
  have hHG : H s = G s :=
    (huniq s hs (H s) (hH s hs) (hlog s hs).2 (hlog s hs).1).trans
      (huniq s hs (G s) (hG s) (hwin s hs) (hGe s hs).2).symm
  -- Uniqueness transfers the already established band correspondence and gap.
  simpa only [hHG] using And.intro (hopen s hs) (hGband s hs)
end UnitaryProducts.PaperProof
