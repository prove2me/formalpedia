-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rupLocM_of_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:12:54.920205+00:00
-- url     : https://prove2.me/submissions/0ed37dd1-e525-4212-b8ee-ee1fdc68955d

import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Theorems.hex_f6.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_comp_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (h : RUpLocV Tf) : RUpLocM Tf := by
  intro i hi v c z hz γ η κ hsup hrel hl1 hl2 hfun
  obtain ⟨e, he1, he2⟩ := h i hi v c z hz γ η κ hsup hrel hl1 hl2 hfun
  refine ⟨e, he1, fun γ' η' κ' hsup' hrel' hl1' hfun' => ?_⟩
  obtain ⟨hP, hQ, hF⟩ := he2 γ' η' κ' hsup' hrel' hl1' hfun'
  exact rlv_comp_mem Tf i hi v _ _ _ γ γ' η η' κ κ' hsup hsup' hrel hrel' hP hQ hF
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
