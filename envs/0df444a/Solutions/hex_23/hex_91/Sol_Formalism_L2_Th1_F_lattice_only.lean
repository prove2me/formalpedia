-- Prove2me | solution 1 for Formalism.L2.Th1.F.lattice_only
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T01:59:53.067425+00:00
-- url     : https://prove2.me/submissions/4043c2ec-7f48-48ea-a3a9-816f2fa3fdd8

import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_02.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_LatticeOnly
import Theorems.hex_e0.hex_27.Thm_Formalism_L2_Th1_F_LatOnly_wZeta_eq
import Theorems.hex_5d.hex_03.Thm_Formalism_L2_Th1_F_LatOnly_wSigma_eq
import Theorems.hex_ed.hex_3e.Thm_Formalism_L2_Th1_F_LatOnly_wp_eq
import Theorems.hex_5f.hex_7a.Thm_Formalism_L2_Th1_F_LatOnly_G_eq
import Theorems.hex_f1.hex_fd.Thm_Formalism_L2_Th1_F_LatOnly_wEta_eq
import Theorems.hex_36.hex_e4.Thm_Formalism_L2_Th1_F_LatOnly_quasiPeriodConst_eq
import Theorems.hex_20.hex_a2.Thm_Formalism_L2_Th1_F_LatOnly_area_eq
import Theorems.hex_be.hex_eb.Thm_Formalism_L2_Th1_F_LatOnly_sgStar_eq
import Theorems.hex_21.hex_b7.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_area_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
namespace Formalism.L2.Th1.F
theorem _root_.solution : LatticeOnly := by
  intro L L' h
  refine ⟨LatOnly.wZeta_eq h, LatOnly.wSigma_eq h, LatOnly.wEta_eq h, LatOnly.area_eq h,
    LatOnly.quasiPeriodConst_eq h, LatOnly.sgStar_eq h, LatOnly.wp_eq h, ?_, ?_⟩
  · first
      | simp only [PeriodPair.g₂, LatOnly.G_eq h]
      | (unfold PeriodPair.g₂
         rw [LatOnly.G_eq h])
      | (unfold PeriodPair.g₂
         done)
  · first
      | simp only [PeriodPair.g₃, LatOnly.G_eq h]
      | (unfold PeriodPair.g₃
         rw [LatOnly.G_eq h])
      | (unfold PeriodPair.g₃
         done)
end Formalism.L2.Th1.F
