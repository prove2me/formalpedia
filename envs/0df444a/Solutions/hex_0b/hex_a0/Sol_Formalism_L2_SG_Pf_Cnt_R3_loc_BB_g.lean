-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.loc_BB_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:34:41.937587+00:00
-- url     : https://prove2.me/submissions/6fe3c3cb-6d63-4b1d-8347-023a6df7316b

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Theorems.hex_ab.hex_d0.Thm_Formalism_L2_SG_Pf_Cnt_R3_e_mem_MMg
import Theorems.hex_eb.hex_9f.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R3_e__mem_MMg_585b636d40d4
import Theorems.hex_58.hex_6a.Thm_Formalism_L2_SG_Pf_Cnt_R3_MMg_le_BB
import Theorems.hex_0b.hex_37.Thm_Formalism_L2_SG_Pf_Cnt_R3_XS_le_locP_e
import Theorems.hex_97.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_le_locP__117d4f548bbf
import Theorems.hex_3e.hex_41.Thm_P2M_Formalism_L2_SG_Pf_locP_le_locP__84d047930c3e
import Theorems.hex_4c.hex_7f.Thm_P2M_Formalism_L2_SG_Pf_localization_mono__4692a192cae6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7) {T T' : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution (P : Ideal (𝓞 D.host.E)) [P.IsPrime] (hg : ((gS D : ℕ) : 𝓞 D.host.E) ∈ P) :
    Formalism.HermitianLatticesTheory.localization₂ P (BB D F0 F') = Formalism.HermitianLatticesTheory.localization₂ P (MMg D F0 F') := by
  refine le_antisymm (Formalism.L2.SG.Pf.locP_le_locP' (sup_le (sup_le (Formalism.L2.SG.Pf.le_locP' _ _) ?_) ?_))
    (Formalism.L2.SG.Pf.localization_mono' (MMg_le_BB D F0 F'))
  · refine (XS_le_locP_e D F0 P hg).trans (Formalism.L2.SG.Pf.localization_mono' (Submodule.span_le.2 ?_))
    rintro _ ⟨a, rfl⟩; exact e_mem_MMg D F0 F' a
  · refine (XS_le_locP_e D F'.fl P hg).trans (Formalism.L2.SG.Pf.localization_mono' (Submodule.span_le.2 ?_))
    rintro _ ⟨a, rfl⟩; exact e'_mem_MMg D F0 F' a
end Formalism.L2.SG.Pf.Cnt.R3
