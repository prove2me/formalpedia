-- Prove2me | solution 1 for GlobalTheory.Div.SmoothLimsup.continuousAt_of_smoothOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:48:53.786308+00:00
-- url     : https://prove2.me/submissions/01b715a3-0e33-43b5-b260-e15249994bc4

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_0f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothContinuousLimsupExtEq
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.Div GlobalTheory.Div.SmoothLimsup
namespace GlobalTheory.Div.SmoothLimsup
theorem _root_.solution {D : ℕ} {Y : Type} [TopologicalSpace Y]
    (A : ReciprocityTheory.AnForm.M.FinHolAtlas D Y) (S : Set Y) (u : Y → ℝ) (hS : IsOpen S)
    (hu : A.SmoothOn S u) {y : Y} (hy : y ∈ S) : ContinuousAt u y := by
  obtain ⟨j, hj⟩ := A.cover y
  set c := A.chart j
  have hT : IsOpen (c.target ∩ c.symm ⁻¹' S) := c.isOpen_inter_preimage_symm hS
  have hmem : c y ∈ c.target ∩ c.symm ⁻¹' S := ⟨c.map_source hj, by simpa [c.left_inv hj] using hy⟩
  have h1 : ContinuousAt (u ∘ c.symm) (c y) :=
    ((hu j).continuousOn).continuousAt (hT.mem_nhds hmem)
  have h2 : ContinuousAt c y := c.continuousAt hj
  have h3 : ContinuousAt ((u ∘ c.symm) ∘ c) y := h1.comp h2
  refine h3.congr ?_
  filter_upwards [c.open_source.mem_nhds hj] with x hx
  simp [c.left_inv hx]
end GlobalTheory.Div.SmoothLimsup
