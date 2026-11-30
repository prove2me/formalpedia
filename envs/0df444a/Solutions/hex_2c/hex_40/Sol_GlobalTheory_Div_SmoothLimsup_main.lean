-- Prove2me | solution 1 for GlobalTheory.Div.SmoothLimsup.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:00:08.372311+00:00
-- url     : https://prove2.me/submissions/12553179-4e66-466b-aee1-fe2c57e25d12

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_0f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothContinuousLimsupExtEq
import Theorems.hex_1e.hex_43.Thm_GlobalTheory_Div_SmoothLimsup_continuousAt_of_smoothOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.Div GlobalTheory.Div.SmoothLimsup
namespace GlobalTheory.Div.SmoothLimsup
theorem _root_.solution : ∀ (D : ℕ) (Y : Type) [TopologicalSpace Y] (A : ReciprocityTheory.AnForm.M.FinHolAtlas D Y) (S : Set Y) (u : Y → ℝ), IsOpen S → A.SmoothOn S u → ContinuousOn u S ∧ ∀ y ∈ S, GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.limsupExt S u y = u y := by
  intro D Y _ A S u hS hu
  refine ⟨fun y hy => (continuousAt_of_smoothOn A S u hS hu hy).continuousWithinAt, ?_⟩
  intro y hy
  unfold GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.limsupExt
  rw [nhdsWithin_eq_nhds.mpr (hS.mem_nhds hy)]
  exact ((continuous_coe_real_ereal.tendsto (u y)).comp
    (continuousAt_of_smoothOn A S u hS hu hy)).limsup_eq
end GlobalTheory.Div.SmoothLimsup
