-- Prove2me | solution 1 for GlobalTheory.GaugeSubExists.expSub_image_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:10:01.721421+00:00
-- url     : https://prove2.me/submissions/5b913b77-fb2a-40b1-9553-9469df9f6561

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_5a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRiemannianHaarUnitaryJSubgroupOfAlgebra
import Theorems.hex_f1.hex_c6.Thm_GlobalTheory_GaugeSubExists_exists_log
import Theorems.hex_dd.hex_60.Thm_GlobalTheory_GaugeConst_continuous_uMat
import Theorems.hex_3d.hex_0a.Thm_GlobalTheory_GaugeConst_expJ_image_mem_nhds
import Theorems.hex_db.hex_db.Thm_GlobalTheory_UpqExpChart_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open Filter Topology Metric Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.GaugeSubExists
open GlobalTheory.GaugeConst
variable {n : ℕ}
namespace GlobalTheory.GaugeSubExists
theorem _root_.solution (ε : Fin n → Bool) (A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hA : ∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A) {U : Set ↥(A ⊓ lieJ ε)} (hU : U ∈ 𝓝 (0 : ↥(A ⊓ lieJ ε))) :
    expSub ε A hA '' U ∈ 𝓝 (1 : algSub ε A hA) := by
  obtain ⟨e, he, h0⟩ := UpqExpChart.exists_chart (n := Fin n)
  have hinj : Set.InjOn NormedSpace.exp e.source := he ▸ e.injOn
  have hs := e.open_source.mem_nhds h0
  obtain ⟨T, hT, hTU⟩ := (mem_nhds_subtype _ _ _).1 hU
  have h1 : expJ ε '' (Subtype.val ⁻¹' (T ∩ e.source)) ∈ 𝓝 (1 : UJ ε) :=
    expJ_image_mem_nhds ε (continuous_subtype_val.continuousAt.preimage_mem_nhds (inter_mem hT hs))
  have h2 : Subtype.val ⁻¹' (expJ ε '' (Subtype.val ⁻¹' (T ∩ e.source))) ∈ 𝓝 (1 : algSub ε A hA) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds h1
  have hc : Continuous fun g : algSub ε A hA => (⟨uMat g.1 - 1, g.2⟩ : A) :=
    (((continuous_uMat ε).comp continuous_subtype_val).sub continuous_const).subtype_mk _
  have h3 : Tendsto (fun g : algSub ε A hA => (⟨uMat g.1 - 1, g.2⟩ : A)) (𝓝 1) (𝓝 0) :=
    hc.tendsto' 1 0 (Subtype.ext (sub_self (1 : Matrix (Fin n) (Fin n) ℂ)))
  filter_upwards [h2, h3.eventually (exists_log A hA hs)] with g hg1 hg2
  obtain ⟨X, hX, hXg⟩ := hg1
  obtain ⟨Y, hYA, hY, hYg⟩ := hg2
  have h4 : NormedSpace.exp X.1 = uMat g.1 := congrArg uMat hXg
  have h5 : NormedSpace.exp Y = uMat g.1 := sub_left_injective hYg
  have h6 : X.1 = Y := hinj hX.2 hY (h4.trans h5.symm)
  exact ⟨⟨X.1, h6 ▸ hYA, X.2⟩, hTU hX.1, Subtype.ext hXg⟩
end GlobalTheory.GaugeSubExists
