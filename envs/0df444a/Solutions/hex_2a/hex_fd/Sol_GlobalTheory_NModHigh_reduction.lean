-- Prove2me | solution 1 for GlobalTheory.NModHigh.reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:05:06.909357+00:00
-- url     : https://prove2.me/submissions/85a35532-0df8-497f-8fd5-39de8b6b7b9a

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_62.hex_6b.Thm_GlobalTheory_NModHigh_modHigh_top_dat
import Theorems.hex_57.hex_ad.Thm_GlobalTheory_NModHigh_modHigh_isotypic
import Theorems.hex_83.hex_9e.Thm_GlobalTheory_NModHigh_imageStable_top_hom
import Theorems.hex_ac.hex_3c.Thm_GlobalTheory_NModHigh_imageStable_isotypic
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S
import Theorems.hex_0e.hex_39.Thm_GlobalTheory_BK_Descent_act_conn
import Theorems.hex_4d.hex_ae.Thm_GlobalTheory_BK_Hom_app_conn
import Theorems.hex_9c.hex_23.Thm_GlobalTheory_BK_Hom_app_mem_ext
import Theorems.hex_bc.hex_8c.Thm_GlobalTheory_T_breuilRing_mod_high_degree_property


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.NModHigh
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Algebra O K] [IsUnitBall O K] (l e a : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e]
    [NeZero a] [TameDescentExponentData K l e a], GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds.Reduction O K l e a := by
  intro O K _ _ _ _ _ _ l e a _ _ _ _ _
  have hR : RingModHigh O K l e := GlobalTheory.T.breuilRing_mod_high_degree_property O K l e a
  refine ⟨hR, fun ι _ _ η H D => ⟨modHigh_top_dat hR D, fun ζ x => D.desc.act_conn _ x,
    fun c => modHigh_isotypic hR D c⟩, fun ι κ _ _ _ _ η H B₁ B₂ F => ⟨fun x hx =>
      ⟨F.app_mem_ext (A_le_S l e) hx, F.app_conn x⟩, imageStable_top_hom hR F,
      fun c => imageStable_isotypic hR F c⟩⟩
end GlobalTheory.NModHigh
