-- Prove2me | solution 1 for Gp91.GlobalTheory.SmMapAct.smMap_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T02:01:19.325484+00:00
-- url     : https://prove2.me/submissions/63e50613-2afb-4f6f-b945-ace833515c2b

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_4f.hex_f8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionDiscreteSeriesPropertiesStatement
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_64.hex_83.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_SmoothMapsClosure
import Theorems.hex_fd.hex_2d.Thm_Gp91_GlobalTheory_SmMapAct_semiBd_of_cw
import Theorems.hex_d1.hex_c5.Thm_Gp91_GlobalTheory_SmMapAct_cw_of_semiBd
import Theorems.hex_b0.hex_72.Thm_Gp91_GlobalTheory_SmMapAct_SemiBd_add
import Theorems.hex_df.hex_e9.Thm_Gp91_GlobalTheory_SmMapAct_SemiBd_mul
import Theorems.hex_d0.hex_6b.Thm_Gp91_GlobalTheory_SmMapAct_dsigW_lin
import Theorems.hex_52.hex_01.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_smooth_add
import Theorems.hex_a9.hex_1b.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_smooth_smul
import Theorems.hex_f1.hex_dc.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_smooth_add
import Theorems.hex_02.hex_72.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_smooth_smul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory Gp91.GlobalTheory.SmMapAct
open PI.UpqRep
variable {k r : ℕ}
variable {ε : Fin (2 * r + k + 1) → Bool} {mu : Fin (2 * r + k + 1) → ℝ} {R : Rep k r}
namespace Gp91.GlobalTheory.SmMapAct
theorem _root_.solution (hK : PI.KFinSmooth) {R₀ : Rep k r} (hR : R.IsDG ε mu) {T T' : R₀.H → R.H} (a : ℂ)
    (hT : SmMap R₀ R T) (hT' : SmMap R₀ R T') : SmMap R₀ R (fun v => a • T v + T' v) where
  mem v hv := Formalism.FourierDecayAlt.P.DDSmoothness.smooth_add (Formalism.FourierDecayAlt.P.DDSmoothness.smooth_smul a (hT.mem v hv)) (hT'.mem v hv)
  add v hv w hw := by
    rw [hT.add v hv w hw, hT'.add v hv w hw, smul_add]
    abel
  smul b v hv := by
    rw [hT.smul b v hv, hT'.smul b v hv, smul_add, smul_comm]
  cont W hW := by
    refine cw_of_semiBd R₀ (((semiBd_of_cw R₀ (hT.cont W hW)).mul (norm_nonneg a)).add
      (semiBd_of_cw R₀ (hT'.cont W hW))) (fun v hv => ?_)
    rw [dsigW_lin hK hR W hW a (hT.mem v hv) (hT'.mem v hv)]
    exact (norm_add_le _ _).trans (by rw [norm_smul])
end Gp91.GlobalTheory.SmMapAct
