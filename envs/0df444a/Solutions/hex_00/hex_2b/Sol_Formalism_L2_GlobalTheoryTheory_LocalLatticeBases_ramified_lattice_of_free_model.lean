-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_lattice_of_free_model
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:37:54.316174+00:00
-- url     : https://prove2.me/submissions/e209237a-1d59-44c6-a43a-6e2dc50906b3

import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_17.hex_91.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedRankEqFinrank
import Definitions.hex_76.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ExistsIntegerSmulMemOfSpanTop
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Theorems.hex_b6.hex_cf.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_max_slope_le_of_model
import Theorems.hex_ca.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_rank_formula
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Classical NumberField
theorem ramified_lattice_props_of_model (D : D7) (u : D.what₂.Word) (M : FreeRankModel (D.mem u).A) (hS : HidaSetting D u) (hd : 0 < D.duS u)
    (hb : RamifiedSlopeFormula D u) (hl : LatticeInclusionLength D u) : Conclusion2 D u :=
  ⟨ramified_rank_formula D u M hS, hb, ramified_max_slope_le_of_model D u M hS hd, hl⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
end
end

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
theorem solution
    (h : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → HidaSetting D u → admS D u →
      Nonempty (FreeRankModel (D.mem u).A) ∧ 0 < D.duS u ∧ RamifiedSlopeFormula D u ∧ LatticeInclusionLength D u) : RamifiedLatticeFamily := by
  intro D u hF hS hA
  obtain ⟨⟨M⟩, hd, hb, hl⟩ := h D u hF hS hA
  exact ramified_lattice_props_of_model D u M hS hd hb hl
