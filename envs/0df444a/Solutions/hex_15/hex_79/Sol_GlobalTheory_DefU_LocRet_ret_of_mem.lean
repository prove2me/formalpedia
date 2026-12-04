-- Prove2me | solution 1 for GlobalTheory.DefU.LocRet.ret_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:44:10.165873+00:00
-- url     : https://prove2.me/submissions/a8e97b8a-972c-44af-be93-0518a50b9170

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Theorems.hex_14.hex_c7.Thm_P2M_GlobalTheory_DefU_LocRet_ga_ext__17feec36489b
import Theorems.hex_3e.hex_87.Thm_GlobalTheory_DefU_LocRet_localProj_unitaryAdelicLocalRetractionEnd_of_under_eq
import Theorems.hex_b1.hex_fe.Thm_GlobalTheory_DefU_LocRet_mem_locU_inf
import Theorems.hex_4c.hex_44.Thm_GlobalTheory_DefU_LocRet_mem_locU_ne
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
noncomputable section
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.LocRet
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (w : HeightOneSpectrum (𝓞 E))
variable {w} {n : ℕ}
namespace GlobalTheory.DefU.LocRet
theorem _root_.solution (x : locU n w) : ret w n x = x := by
  refine Subtype.ext (Subtype.ext (ga_ext' ?_ fun v => ?_))
  · exact (infiniteProj_unitaryAdelicLocalRetractionEnd_eq_one x.1).trans (mem_locU_inf x.2).symm
  · by_cases hv : v.under (𝓞 (maximalRealSubfield E)) = w.under (𝓞 (maximalRealSubfield E))
    · exact localProj_unitaryAdelicLocalRetractionEnd_of_under_eq hv x.1
    · exact (localProj_unitaryAdelicLocalRetractionEnd_of_under_ne hv x.1).trans (mem_locU_ne x.2 hv).symm
end GlobalTheory.DefU.LocRet
