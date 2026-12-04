-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.framesAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:12:53.964555+00:00
-- url     : https://prove2.me/submissions/18a9d162-4f58-45a9-8e1d-b0be412cf1b5

import Definitions.hex_8b.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfClassesFrames
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_25.hex_9e.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfClasses
import Theorems.hex_70.hex_e8.Thm_Formalism_L2_GlobalTheoryTheory_Br_gramN_posDef_at
import Theorems.hex_d5.hex_ad.Thm_Formalism_L2_GlobalTheoryTheory_Br_gramP_posDef_at
import Theorems.hex_ce.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_Br_exists_on_of_posDef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix
open scoped ComplexOrder
variable {D : D7}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution : FramesAt := by
  intro D u Ch chOf Tf s
  constructor
  · have h := fun τ => exists_on_of_posDef (gramC (gramN D D.R.m le_rfl) (embS D s) τ) (gramN_posDef_at Tf (embS D s τ))
    choose o ho1 ho2 using h
    exact ⟨⟨o, ho1⟩, fun τ => Or.inl (ho2 τ)⟩
  · have h := fun τ => exists_on_of_posDef (gramC (gramP D) (embS D s) τ) (gramP_posDef_at Tf (embS D s τ))
    choose o ho1 ho2 using h
    exact ⟨⟨o, ho1⟩, fun τ => Or.inl (ho2 τ)⟩
end Formalism.L2.GlobalTheoryTheory.Br
