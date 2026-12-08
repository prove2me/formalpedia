-- Prove2me | solution 1 for GlobalTheory.LocFlat.ContrBil.comp_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:25:40.85393+00:00
-- url     : https://prove2.me/submissions/a1ac7c45-001a-4356-8c6b-c6274b3993e7

import Mathlib
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContrFactor
import Definitions.hex_fc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastColumnDatumTensorMemSchwartzBruhat
import Definitions.hex_25.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsContrBilinear
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix ValuativeRel GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.LocFlat GlobalTheory.LocFlat.ContrBil
open GlobalTheory.LocFlat.LastColumn
namespace GlobalTheory.LocFlat.ContrBil
theorem _root_.solution {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] {f : Y → ℂ} (hf : f ∈ SB Y)
    {i : X → Y} (hi : Continuous i) {r : Y → X} (hr : Continuous r) (hri : ∀ x, r (i x) = x) :
    (fun x => f (i x)) ∈ SB X := by
  refine ⟨hf.1.comp_continuous hi, HasCompactSupport.intro (hf.2.image hr) fun x hx => ?_⟩
  exact image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, hri x⟩
end GlobalTheory.LocFlat.ContrBil
