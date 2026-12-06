-- Prove2me | solution 2 for GlobalTheory.LoopC.RowGlue.glue_unimodular_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:48:19.532+00:00
-- url     : https://prove2.me/submissions/94c97951-a9ff-416f-9ffe-d36ad401f351

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_76.hex_25.Thm_GlobalTheory_LoopC_RowGlue_StarStable_zpow
import Theorems.hex_f3.hex_43.Thm_GlobalTheory_LoopC_RowGlue_hypFrame
import Theorems.hex_f3.hex_da.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_unimodular_iff
import Theorems.hex_42.hex_6a.Thm_GlobalTheory_LoopC_RowGlue_ddS_ne_zero
import Theorems.hex_2d.hex_d9.Thm_GlobalTheory_LoopC_RowGlue_ddS_stable
import Theorems.hex_3d.hex_b0.Thm_GlobalTheory_LoopC_RowGlue_mem_Wb
import Theorems.hex_77.hex_30.Thm_GlobalTheory_LoopC_RowGlue_glue_eq
import Theorems.hex_4e.hex_99.Thm_GlobalTheory_PairingLevels_Rep_zpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {L : LatV D}
namespace GlobalTheory.LoopC.RowGlue
theorem _root_.solution (he : F0.e = D.sp.hypE) (hL : ∀ w ∈ L, w ∈ Wb D) :
    IsUnimodular (hS D).hT (XS D F0 ⊔ L ⊔ YS D) ↔ dual (hS D).hT L ⊓ toO (hS D) (Wb D) = L := by
  rw [glue_eq he, (hypFrame D).unimodular_iff (fun w hw => (mem_Wb D w).1 (hL w hw))
    (fun a => zpow_ne_zero _ (ddS_ne_zero D)) (fun a => (ddS_stable D).zpow (ddS_ne_zero D) _)
    (fun a => zpow_neg _ _)]
  refine ⟨fun H => Submodule.ext fun w => ⟨fun a => (H w ((mem_Wb D w).1 a.2)).1 a.1,
    fun a => ⟨(H w ((mem_Wb D w).1 (hL w a))).2 a, hL w a⟩⟩, fun H w hw => ⟨fun a => ?_, fun a => ?_⟩⟩
  · rw [← H]; exact ⟨a, (mem_Wb D w).2 hw⟩
  · rw [← H] at a; exact a.1
end GlobalTheory.LoopC.RowGlue
