-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.loc_BB_ng
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:34:38.327479+00:00
-- url     : https://prove2.me/submissions/db62a94c-bcae-4287-9a2f-04045faf30f0

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Theorems.hex_59.hex_ea.Thm_Formalism_L2_SG_Pf_Cnt_R3_UUS_le_BB
import Theorems.hex_1c.hex_09.Thm_Formalism_L2_SG_Pf_Cnt_R3_e_mem_XS
import Theorems.hex_62.hex_2f.Thm_Formalism_L2_SG_Pf_Cnt_R3_fvec_cast
import Theorems.hex_f2.hex_87.Thm_Formalism_L2_SG_Pf_Cnt_R3_fvec_last
import Theorems.hex_62.hex_c7.Thm_Formalism_L2_SG_Pf_Cnt_R3_g_ne
import Theorems.hex_15.hex_7e.Thm_Formalism_L2_SG_Pf_Cnt_R3_smulO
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
theorem _root_.solution (P : Ideal (𝓞 D.host.E)) [P.IsPrime] (hg : ((gS D : ℕ) : 𝓞 D.host.E) ∉ P) :
    Formalism.HermitianLatticesTheory.localization₂ P (BB D F0 F') = Formalism.HermitianLatticesTheory.localization₂ P (UUS D F0 F') := by
  have hX0 : XS D F0 ≤ UUS D F0 F' := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have hX1 : XS D F'.fl ≤ UUS D F0 F' := le_sup_right.trans le_sup_left
  have hz0 : F0.z ∈ UUS D F0 F' :=
    (show Submodule.span (𝓞 D.host.E) {F0.z} ≤ UUS D F0 F' from
      le_sup_right.trans (le_sup_left.trans le_sup_left)) (Submodule.mem_span_singleton_self _)
  have hz1 : F'.fl.z ∈ UUS D F0 F' :=
    (show Submodule.span (𝓞 D.host.E) {F'.fl.z} ≤ UUS D F0 F' from le_sup_right)
      (Submodule.mem_span_singleton_self _)
  have hf0 : ∀ i, F0.fvec i ∈ UUS D F0 F' := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [fvec_last]; exact hz0
    | cast a => rw [fvec_cast]; exact hX0 (e_mem_XS D F0 a)
  have hf1 : ∀ i, F'.fl.fvec i ∈ UUS D F0 F' := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [fvec_last]; exact hz1
    | cast a => rw [fvec_cast]; exact hX1 (e_mem_XS D F'.fl a)
  refine le_antisymm (Formalism.L2.SG.Pf.locP_le_locP' (sup_le (sup_le ?_ ?_) ?_))
    (Formalism.L2.SG.Pf.localization_mono' (UUS_le_BB D F0 F'))
  · rw [MMg, Submodule.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨b, rfl⟩)
    · exact Formalism.L2.SG.Pf.le_locP' _ _ (hf0 i)
    · refine ⟨((gS D : ℕ) : 𝓞 D.host.E), hg, ?_⟩
      rw [smulO, map_natCast, smul_smul, mul_inv_cancel₀ (g_ne D), one_smul]
      exact Submodule.sub_mem _ (hf1 b) (hf0 b)
  · exact hX0.trans (Formalism.L2.SG.Pf.le_locP' _ _)
  · exact hX1.trans (Formalism.L2.SG.Pf.le_locP' _ _)
end Formalism.L2.SG.Pf.Cnt.R3
