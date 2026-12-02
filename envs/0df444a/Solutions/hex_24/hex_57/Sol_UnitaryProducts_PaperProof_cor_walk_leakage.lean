-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cor_walk_leakage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:28.547445+00:00
-- url     : https://prove2.me/submissions/e989813a-9c68-488e-b1bc-7112a12e38d3

module
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_9e.hex_ab.Def_UnitaryProducts_PaperProof_WalkBandProjector
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_f7.hex_de.Def_UnitaryProducts_PaperProof_CorWalkLeakage
public import Theorems.hex_ef.hex_fb.Thm_UnitaryProducts_PaperProof_walk_band_gap_minimum
public import Theorems.hex_3f.hex_bf.Thm_UnitaryProducts_PaperProof_open_turn_band_projector
public import Theorems.hex_14.hex_94.Thm_UnitaryProducts_PaperProof_walk_comparison_of_log
public import Theorems.hex_3d.hex_2c.Thm_UnitaryProducts_PaperProof_prop_transfer
public import Theorems.hex_ac.hex_2d.Thm_UnitaryProducts_PaperProof_spectralWindowProjector_evol
public import Theorems.hex_4a.hex_8b.Thm_UnitaryProducts_PaperProof_walk_band_family_iff
public import Theorems.hex_3e.hex_b1.Thm_UnitaryProducts_PaperProof_walk_band_log_support
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_ea.hex_ca.Thm_UnitaryProducts_Paper_evolution_spec
public import Theorems.hex_b5.hex_28.Thm_UnitaryProducts_Paper_hasWidth_iff
public import Theorems.hex_dd.hex_80.Thm_UnitaryProducts_Prose_eq_of_evol_eq_open_turn
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary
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
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
namespace UnitaryProducts.PaperProof
theorem _root_.solution (W : ℝ → 𝕄) (α β : ℝ → ℝ)
    (hband : HasUnitaryBand W α β) (hc : ContDiffOn ℝ 2 W K) :
    let ϑ := sInf ((fun s ↦ spectralWindowGap true (W s) (α s) (β s)) '' K)
    let w := 2 * π - ϑ
    let P := spectralWindowProjector true (W 0) (α 0) (β 0)
    let Q := spectralWindowProjector true (W 1) (α 1) (β 1)
    ∃ H : ℝ → 𝕄, IsBandLogarithm W α H ∧ ContDiffOn ℝ 2 H K ∧ HasWidth H w ∧
      ∀ (T : ℕ), 1 ≤ T →
        ‖(1 - Q) * (walk W T).2 * P‖ ≤
          ‖(1 - Q) * evolution H T T * P‖ + walkEnergy w W / T := by
  obtain ⟨hu, horder, hband, hgc⟩ := hband
  intro ϑ w
  have hband' : circularBand W α β := (walk_band_family_iff W α β hu horder).2 hband
  obtain ⟨hϑ, hϑg⟩ := walk_band_gap_minimum W α β hband' hu hgc
  obtain ⟨H, hH, hcH, hlog, hopen, hwidth, _⟩ :=
    walk_band_log_support W α β ϑ hu hc horder hband hgc hϑ hϑg
  have hunique : ∀ s ∈ K, ∀ (B : 𝕄), B.IsHermitian →
      (∀ x ∈ spectrum ℝ B, x ∈ Ioo (α s) (α s + 2 * π)) →
      evol B 1 = W s → B = H s := by
    intro s hs B hB hBopen hBlog
    exact UnitaryProducts.Prose.eq_of_evol_eq_open_turn hB (hH s hs)
      (fun i ↦ hBopen _ (hB.eigenvalues_mem_spectrum_real i))
      (fun i ↦ hopen s hs _ ((hH s hs).eigenvalues_mem_spectrum_real i))
      (hBlog.trans (hlog s hs).symm)
  intro P Q
  refine ⟨H, ⟨hH, hlog, hopen, hunique⟩, hcH, (hasWidth_iff hH).2 hwidth, ?_⟩
  intro T hT
  let U := evolution H T
  have hU := evolution_spec (Nat.cast_pos.mpr (show 0 < T by omega))
    hH
      (UnitaryProducts.Prose.regulated_of_continuousOn hcH.continuousOn)
  have hP := open_turn_band_projector (hH 0 (by norm_num))
    (hopen 0 (by norm_num)) (horder 0 (by norm_num)).2
  have hQ := open_turn_band_projector (hH 1 (by norm_num))
    (hopen 1 (by norm_num)) (horder 1 (by norm_num)).2
  have heP : P = specProj (hH 0 (by norm_num)) {x : ℝ | ∃ θ ∈ Ioo (α 0) (β 0),
      Complex.exp (-I * (θ : ℂ)) = Complex.exp (-I * (x : ℂ))} := by
    dsimp only [P]
    rw [← hlog 0 (by norm_num)]
    exact spectralWindowProjector_evol (hH 0 (by norm_num)) (α 0) (β 0)
  have heQ : Q = specProj (hH 1 (by norm_num)) {x : ℝ | ∃ θ ∈ Ioo (α 1) (β 1),
      Complex.exp (-I * (θ : ℂ)) = Complex.exp (-I * (x : ℂ))} := by
    dsimp only [Q]
    rw [← hlog 1 (by norm_num)]
    exact spectralWindowProjector_evol (hH 1 (by norm_num)) (α 1) (β 1)
  rw [heP, heQ]
  have hcomparison := walk_comparison_of_log T (by omega) W H hH
    (by linarith) hcH hlog hwidth U hU
  have htransfer := prop_transfer (U := U T) (W := (walk W T).2) hP.2.1 hQ.2.1 hP.2.1 hQ.2.1
    (evol_mem_unitary (hH 1 (by norm_num)) (1 / 2))
    (evol_mem_unitary (hH 0 (by norm_num)) (-(1 / 2)))
    (hQ.2.2 (1 / 2)).symm (hP.2.2 (-(1 / 2))).symm
  simp only [sub_self, norm_zero, add_zero, mul_zero] at htransfer
  have hdiff := (le_abs_self _).trans (htransfer.trans hcomparison)
  linarith
end UnitaryProducts.PaperProof
