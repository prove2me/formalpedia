-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.clsLat_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:30:12.09475+00:00
-- url     : https://prove2.me/submissions/5459c08a-725c-43b7-866c-4189dfd6ab7f

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
import Theorems.hex_ef.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_finrank_E
import Theorems.hex_44.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_relIndex_of_equiv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {D : D7} (X : Formalism.L2.Herm.FullTied D) (u : D.what₂.Word) (i : ℕ) (hi : i ≤ D.R.m)
    (c : (D.mem u).C.cls i) :
    (D.clsLat u i c).toAddSubgroup.relIndex (Formalism.MainNotions.flipTwoThree.dualSub (D.sp.X i) (D.clsLat u i c)) =
      Formalism.MainNotions.flipTwoThree.Tu D u ^ (2 * D.R.f) := by
  rw [relIndex_of_equiv _ _ _ ((X.atT u).disc i hi c), finrank_E]
  rfl
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
