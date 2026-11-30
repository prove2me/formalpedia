-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.snoc_zero_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:36:44.902032+00:00
-- url     : https://prove2.me/submissions/920808dc-7f59-43fb-859e-f549de633eb7

import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Theorems.hex_57.hex_cc.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_snoc_zero_castSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
theorem _root_.solution (r : ℕ) : Function.Injective (snoc0 (E := E) r) := by
  intro y y' h
  funext j
  have := congrFun h j.castSucc
  rwa [snoc_zero_castSucc, snoc_zero_castSucc] at this
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
