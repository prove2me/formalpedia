-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_lattice_of_free_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:52:21.021354+00:00
-- url     : https://prove2.me/submissions/461b479c-3023-4264-8b1b-e740818e7faf

import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_17.hex_91.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedRankEqFinrank
import Definitions.hex_76.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ExistsIntegerSmulMemOfSpanTop
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Theorems.hex_13.hex_28.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_lattice_props_of_model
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Classical NumberField
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution
    (h : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → HidaSetting D u → admS D u →
      Nonempty (FreeRankModel (D.mem u).A) ∧ 0 < D.duS u ∧ RamifiedSlopeFormula D u ∧ LatticeInclusionLength D u) : RamifiedLatticeFamily := by
  intro D u hF hS hA
  obtain ⟨⟨M⟩, hd, hb, hl⟩ := h D u hF hS hA
  exact ramified_lattice_props_of_model D u M hS hd hb hl
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
