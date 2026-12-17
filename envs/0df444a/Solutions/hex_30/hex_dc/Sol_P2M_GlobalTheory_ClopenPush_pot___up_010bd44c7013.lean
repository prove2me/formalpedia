-- Prove2me | solution 1 for P2M_GlobalTheory_ClopenPush_pot___up_010bd44c7013
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:08:16.100536+00:00
-- url     : https://prove2.me/submissions/456c71ef-ad3d-4ab6-8ed1-b6ad2ddfcfd3

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSecOfNot
import Theorems.hex_0d.hex_7b.Thm_GlobalTheory_ClopenPush_choose_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Topology
open ReciprocityTheory.AnForm.M (LocPot)
open GlobalTheory GlobalTheory.ClopenPush
open scoped Classical
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (u : Y → X)
variable {u}
variable (hu : IsOpenEmbedding u) (hc : IsClosed (range u)) (P : LocPot Y) (s : Y → Y → ℂ)
namespace GlobalTheory.ClopenPush
theorem _root_.solution (y y' : Y) : (pot u hu hc P).φ (u y) (u y') = P.φ y y' := by
  change (if h : u y ∈ range u then (if hz : u y' ∈ range u then P.φ h.choose hz.choose else 0)
    else 0) = _
  rw [dif_pos (mem_range_self y), dif_pos (mem_range_self y'), choose_eq hu.injective,
    choose_eq hu.injective]
end GlobalTheory.ClopenPush
