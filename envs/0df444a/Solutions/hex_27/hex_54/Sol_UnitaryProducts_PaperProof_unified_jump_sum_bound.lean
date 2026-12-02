-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unified_jump_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:16:03.719333+00:00
-- url     : https://prove2.me/submissions/10f7b641-673c-414a-be12-c82cf3867adc

module
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Units
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Theorems.hex_a4.hex_31.Thm_UnitaryProducts_PaperProof_unitClockJump_norm_sum
public import Theorems.hex_39.hex_d0.Thm_UnitaryProducts_Corrector_frameBound_mono
public import Theorems.hex_4c.hex_16.Thm_UnitaryProducts_Corrector_frameBound_nonneg
public import Theorems.hex_ab.hex_46.Thm_UnitaryProducts_Corrector_frameLip_nonneg
public import Theorems.hex_8e.hex_6c.Thm_UnitaryProducts_PaperProof_canonical_cell_series_bounds
public import Theorems.hex_89.hex_71.Thm_UnitaryProducts_PaperProof_unified_mesh_integral_of_derivWithin
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_d5.hex_0e.Thm_UnitaryProducts_Paper_norm_le_unitSupNorm
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
namespace UnitaryProducts.PaperProof
theorem _root_.solution {T : ℕ} (hT : 0 < T)
    (H Hd W : ℝ → 𝕄) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hH : ∀ s ∈ K, (H s).IsHermitian)
    (hwidth : ∀ s (hs : s ∈ K), ∀ p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hd : ∀ s ∈ K, HasDerivWithinAt H (Hd s) K s)
    (hcH : ContDiffOn ℝ 2 H K)
    (hcW : ContDiffOn ℝ 1 W K) (hlog : ∀ s ∈ K, evol (H s) 1 = W s) :
    let Hdd := derivWithin Hd K
    let Wd := derivWithin W K
    let g := fun s ↦ frameBound w * ‖Hdd s‖ + (2 * frameLip w) * ‖Wd s‖ * ‖Hd s‖ +
      (frameBound w - frameBound 0) * ‖Hd s‖ ^ 2
    (∑ j ∈ Finset.Icc 1 T, ‖unitClockJump H Hd T j‖) ≤
      (1 / T : ℝ) * ∫ s in (0 : ℝ)..1, g s ∧
    (1 / T : ℝ) * (∫ s in (0 : ℝ)..1, g s) ≤
      (1 / T : ℝ) * (frameBound w * unitSupNorm Hdd +
        (2 * frameLip w) * unitSupNorm Wd * unitSupNorm Hd +
        (frameBound w - frameBound 0) * unitSupNorm Hd ^ 2) := by
  intro Hdd Wd g
  have hder : EqOn Hd (derivWithin H K) K := fun s hs ↦
    ((hd s hs).derivWithin (uniqueDiffOn_Icc_zero_one s hs)).symm
  have hcHd : ContDiffOn ℝ 1 Hd K :=
    (hcH.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)).congr hder
  have hself := canonical_cell_series_bounds hw0 hw hH hwidth hcH
  have heqF : EqOn (fun s ↦ frameOp (H s) (Hd s))
      (fun s ↦ frameOp (H s) (derivWithin H K s)) K :=
    fun s hs ↦ congrArg (frameOp (H s)) (hder hs)
  have hcurve : ContDiffOn ℝ 1 (fun s ↦ frameOp (H s) (Hd s)) K :=
    hself.1.congr heqF
  have hX : ∀ s ∈ K, derivWithin (fun t ↦ evol (H t) 1) K s = Wd s :=
    fun s hs ↦ derivWithin_congr hlog (hlog s hs)
  have hbound : ∀ s ∈ K, ‖derivWithin (fun t ↦ frameOp (H t) (Hd t)) K s‖ ≤ g s := by
    intro s hs
    simpa only [← derivWithin_congr heqF (heqF hs),
      ← derivWithin_congr hder (hder hs), ← hder hs, hX s hs] using (hself.2 s hs).2
  have hHdd : ContinuousOn Hdd K :=
    hcHd.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  have hWd : ContinuousOn Wd K :=
    hcW.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  have hgc : ContinuousOn g K :=
    (continuousOn_const.mul hHdd.norm).add
      ((continuousOn_const.mul hWd.norm).mul hcHd.continuousOn.norm) |>.add
        (continuousOn_const.mul (hcHd.continuousOn.norm.pow 2))
  have htail : 0 ≤ frameBound w - frameBound 0 :=
    sub_nonneg.mpr (frameBound_mono (by norm_num) hw0 hw)
  have hi : IntervalIntegrable g volume 0 1 := hgc.intervalIntegrable_of_Icc zero_le_one
  constructor
  · rw [unitClockJump_norm_sum]
    exact mul_le_mul_of_nonneg_left
      (unified_mesh_integral_of_derivWithin hcurve hbound hi hT) (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hmajor : ∀ s ∈ K, g s ≤ frameBound w * unitSupNorm Hdd +
        (2 * frameLip w) * unitSupNorm Wd * unitSupNorm Hd +
        (frameBound w - frameBound 0) * unitSupNorm Hd ^ 2 := by
      intro s hs
      have hWnonneg : 0 ≤ unitSupNorm Wd :=
        (norm_nonneg (Wd s)).trans (norm_le_unitSupNorm hWd hs)
      have hlinear := mul_le_mul_of_nonneg_left (norm_le_unitSupNorm hHdd hs)
        (frameBound_nonneg hw0)
      have hη : 0 ≤ (2 : ℝ) * frameLip w :=
        mul_nonneg (by norm_num) (frameLip_nonneg hw0)
      have hcross := mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_unitSupNorm hWd hs) hη)
        (norm_le_unitSupNorm hcHd.continuousOn hs) (norm_nonneg _)
        (mul_nonneg hη hWnonneg)
      have hsquare := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_unitSupNorm hcHd.continuousOn hs) 2) htail
      exact add_le_add (add_le_add hlinear hcross) hsquare
    simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one hi
      intervalIntegrable_const hmajor
end UnitaryProducts.PaperProof
