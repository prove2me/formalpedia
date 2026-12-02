-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unified_affine_variation_of_derivWithin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:41:28.241394+00:00
-- url     : https://prove2.me/submissions/bc40c99d-790d-445b-86ab-a5c36389db70

module
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Theorems.hex_af.hex_31.Thm_UnitaryProducts_PaperProof_hasDerivAt_jumpSegment
public import Theorems.hex_35.hex_b1.Thm_UnitaryProducts_PaperProof_contDiff_jumpSegment
public import Theorems.hex_70.hex_77.Thm_UnitaryProducts_PaperProof_width_jumpSegment
public import Theorems.hex_7d.hex_e0.Thm_UnitaryProducts_PaperProof_unified_affine_variation
public import Theorems.hex_96.hex_17.Thm_UnitaryProducts_PaperProof_contDiffOn_frameOp
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {A B Da Db : 𝕄}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hAw : ∀ p q, |hA.eigenvalues p - hA.eigenvalues q| ≤ w)
    (hBw : ∀ p q, |hB.eigenvalues p - hB.eigenvalues q| ≤ w)
    (hpoint : ∀ s ∈ J,
      ‖derivWithin (fun t ↦ frameOp (jumpSegment A B t) (jumpSegment Da Db t)) J s‖ ≤
        frameBound w * ‖derivWithin (jumpSegment Da Db) J s‖ + 2 * frameLip w *
          ‖derivWithin (jumpSegment A B) J s‖ * ‖jumpSegment Da Db s‖) :
    ‖frameOp B Db - frameOp A Da‖ ≤
      frameBound w * ‖Db - Da‖ + 2 * frameLip w * ‖B - A‖ * max ‖Da‖ ‖Db‖ := by
  have hFc : ContDiffOn ℝ 1 (fun t ↦ frameOp (jumpSegment A B t) (jumpSegment Da Db t)) J :=
    contDiffOn_frameOp hw (fun s _ ↦ isHermitian_jumpSegment hA hB s)
      (fun s hs ↦ width_jumpSegment hA hB hAw hBw hs)
      ((contDiff_jumpSegment A B).of_le (by simp)).contDiffOn
      ((contDiff_jumpSegment Da Db).of_le (by simp)).contDiffOn
  apply unified_affine_variation hA hB hw hAw hBw
  intro s hs
  refine ⟨_, (hFc.differentiableOn (by norm_num) s hs).hasDerivWithinAt, ?_⟩
  have hD := (hasDerivAt_jumpSegment Da Db s).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc_zero_one s hs)
  have hE := (hasDerivAt_jumpSegment A B s).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc_zero_one s hs)
  simpa only [hD, hE] using hpoint s hs
end UnitaryProducts.PaperProof
