-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.Tools.local_clause_of_frobenius_hyps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:52:25.730099+00:00
-- url     : https://prove2.me/submissions/8d678e43-a9b9-4518-8171-eb810b409c4d

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Theorems.hex_65.hex_01.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools___pow_ne_one_34eec72fefe3
import Theorems.hex_e7.hex_d8.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_FTool_of
import Theorems.hex_35.hex_90.Thm_Formalism_MainNotions_CrystallineLiftingInputs_RToolNum_holds
import Theorems.hex_23.hex_ca.Thm_Formalism_MainNotions_UnusedSlot80_eq_sum_herm_smul_frame_of_inW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.MainNotions.UnusedSlot80
namespace Formalism.MainNotions.CrystallineLiftingInputs.Tools
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (h1 : Formalism.MainNotions.RamifiedCoefficientChains.adm1 D HW F Cm) (h3 : Formalism.MainNotions.RamifiedCoefficientChains.adm3 D HW F) (h11 : Formalism.MainNotions.RamifiedCoefficientChains.adm11 D) :
    adm16 D HW F Cm := by
  intro l _ K LL hg _
  have hT1 := h1 l K 1 LL hg
  have hP2 := h3 l K 1 LL hg
  exact FTool_of _ hT1.2.2.2.2.1 hT1.2.2.2.2.2.2.1 hT1.2.2.2.2.2.2.2.2.1 hP2.1 hP2.2.1
    ((F l).E K 1 LL hg).tie.clK_res (eq_sum_herm_smul_frame_of_inW (D.loc l) K LL) (h11 l K LL).2.2
    (fun hCA => χ_pow_ne_one (RToolNum_holds (D.loc l) (HW l) K LL hg hCA))
end Formalism.MainNotions.CrystallineLiftingInputs.Tools
