-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.hatv_Y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:24:30.776828+00:00
-- url     : https://prove2.me/submissions/f649ad35-f31d-4161-964f-3ba7e0fbc373

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_60.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLatOfLattice
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_69.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuGlob
import Theorems.hex_5a.hex_b1.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_xu_inv_fix
import Theorems.hex_72.hex_2e.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_xu_e
import Theorems.hex_68.hex_79.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_xu_f
import Theorems.hex_18.hex_06.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_P_fix
import Theorems.hex_6f.hex_e6.Thm_Formalism_L2_SG_Pf_mem_orth_iff_bl
import Theorems.hex_a8.hex_9a.Thm_Formalism_L2_SG_PoincareInHH_Cut_eR_mem_fix
import Theorems.hex_e8.hex_ab.Thm_Formalism_L2_SG_PoincareInHH_Cut_fR_mem_fix
import Theorems.hex_11.hex_ed.Thm_Formalism_L2_SG_PoincareInHH_Cut_hA_crd
import Theorems.hex_45.hex_fe.Thm_Formalism_L2_SG_PoincareInHH_Cut_hA_fmat
import Theorems.hex_8e.hex_06.Thm_Formalism_L2_SG_PoincareInHH_Cut_zR_mem_fix
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution (h : Hfin X u) (y : (VS D).V) (hyL : hatv X u h y ∈ X.B.I.Lf)
    (hyW : y ∈ orth (VS D) (Submodule.span D.host.E (Set.range X.eX ∪ Set.range X.fY ∪ {X.zu u}))) :
    hatv X u h y ∈ Yu X u := by
  have horth := mem_orth_iff_bl.1 hyW
  have hiso : ∀ p, hA X.B.I (X.B.I.fmat ((h : X.B.I.Gf) * X.xu u)⁻¹ *ᵥ p) (hatv X u h y) =
      hA X.B.I p (incl X.B.I (X.crd y)) := fun p => hA_fmat X _ _ _
  refine ⟨hyL, fun a => ?_, fun a => ?_, ?_⟩
  · rw [← xu_inv_fix X u (xu_e X u a), ← P_fix X u h _ (eR_mem_fix X u a), hiso]
    show hA X.B.I (incl X.B.I (X.crd (X.eX a))) (incl X.B.I (X.crd y)) = 0
    rw [hA_crd, horth _ (Submodule.subset_span (Or.inl (Or.inl ⟨a, rfl⟩))), map_zero, map_zero]
  · rw [← xu_inv_fix X u (xu_f X u a), ← P_fix X u h _ (fR_mem_fix X u a), hiso]
    show hA X.B.I (incl X.B.I (X.crd (X.fY a))) (incl X.B.I (X.crd y)) = 0
    rw [hA_crd, horth _ (Submodule.subset_span (Or.inl (Or.inr ⟨a, rfl⟩))), map_zero, map_zero]
  · rw [← P_fix X u h _ (zR_mem_fix X u), hiso]
    show hA X.B.I (incl X.B.I (X.crd (X.zu u))) (incl X.B.I (X.crd y)) = 0
    rw [hA_crd, horth _ (Submodule.subset_span (Or.inr rfl)), map_zero, map_zero]
end Formalism.L2.SG.PoincareInHH.Cut.GU
