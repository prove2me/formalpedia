-- Prove2me | solution 1 for GlobalTheory.DefU.embRet_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T17:47:11.565221+00:00
-- url     : https://prove2.me/submissions/e6fa51a5-a889-45bf-bc97-c36c5c1b8d49

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryArchimedean
import Theorems.hex_5f.hex_8b.Thm_GlobalTheory_DefU_gl_ext_evGL
import Theorems.hex_e2.hex_e9.Thm_GlobalTheory_DefU_evGL_cInf_of_mem
import Theorems.hex_36.hex_d7.Thm_GlobalTheory_DefU_cInf_embRet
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
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open GlobalTheory GlobalTheory.DefU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.DefU
theorem _root_.solution (τ : E →+* ℂ) (x : embU n τ) : embRet τ (x : UA E n) = x := by
  refine Subtype.ext (Subtype.ext (ga_ext ?_ ?_))
  · refine (cInf_embRet τ x.1).trans (gl_ext_evGL fun w => ?_)
    by_cases h : w = InfinitePlace.mk τ
    · subst h
      exact evGL_cutGL_self _ _
    · rw [evGL_cutGL_of_ne h]
      exact (evGL_cInf_of_mem x.2 h).symm
  · exact (pFin_infGL _).trans (MonoidHom.mem_ker.1 x.2.1).symm
end GlobalTheory.DefU
