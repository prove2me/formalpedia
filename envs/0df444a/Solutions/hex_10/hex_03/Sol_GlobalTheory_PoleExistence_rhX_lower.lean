-- Prove2me | solution 1 for GlobalTheory.PoleExistence.rhX_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:28:47.936698+00:00
-- url     : https://prove2.me/submissions/a71ab2af-2f54-4f70-9784-272d5cb2f9fd

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
import Definitions.hex_f8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsSmoothStepSharpSlope
import Definitions.hex_94.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContDiffAtLogMinorProd
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_f1.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_LeviVA
import Definitions.hex_e0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDetGe
import Theorems.hex_48.hex_96.Thm_GlobalTheory_PoleExistence_rhX_lower_orth
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_Up_IsPole_rmul
import Theorems.hex_4a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_invF_mem
import Theorems.hex_83.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_assoc
import Theorems.hex_54.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_invF
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_oneF
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_rmul
import Theorems.hex_20.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ortho_holds
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.PoleExistence
open GlobalTheory.Up GlobalTheory.MinorRatioNear
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PoleExistence
theorem _root_.solution {r : ℕ} (X : Data E r) {x : Frame X.Ψ r} (hx : x ∈ X.dom) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ y in 𝓝 x, y ∈ X.dom → ∀ x2, IsOrth X x2 → rhX X x2 x - t ≤ rhX X x2 y := by
  obtain ⟨x1, h1, b, hb, rfl⟩ := ortho_holds r X x hx
  have hb' := ExtFPf.invF_mem X hb
  have hc : Continuous fun y : Frame X.Ψ r => rmul y (ExtFPf.invF X b) := continuous_pi fun τ => by
    have hm : Continuous fun x : Frame X.Ψ r => mat x τ := continuous_apply τ
    exact hm.matrix_mul continuous_const
  have e : rmul (rmul x1 b) (ExtFPf.invF X b) = x1 := by
    rw [ExtFPf.rmul_assoc, ExtFPf.rmul_invF X hb, ExtFPf.rmul_oneF]
  have h := rhX_lower_orth X h1 ht
  rw [← e] at h
  filter_upwards [hc.continuousAt.eventually h] with y hy hyd x2 h2
  have := hy (OntoS.dom_rmul X hyd hb') x2 h2
  rwa [rhX_rmul _ _ hb', rhX_rmul _ _ hb'] at this
end GlobalTheory.PoleExistence
