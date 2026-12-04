-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.hecke_ramified_zero_of_matchings_and_du
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:37:00.074377+00:00
-- url     : https://prove2.me/submissions/66505263-4f32-42fe-88af-2ce938a9751a

import Definitions.hex_18.hex_14.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_TrpDia
import Definitions.hex_4a.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_UpMatch
import Definitions.hex_28.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnDiaMatch0FHolds
import Definitions.hex_06.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_HeckeRamifiedZeroOfMatchingsAndDu
import Theorems.hex_36.hex_9a.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedDiagonal_hecke_ramified_zero_of_same_place
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
theorem _root_.solution (hS : SameAll) (h6 : DUAll) :
    ∀ (D : D7) (u : D.what₂.Word), HidaSetting D u → RT.ConcreteFormsLevelZero D u → HeckeRamifiedLevelZero D u := by
  intro D u hs ht
  obtain ⟨hf, -⟩ := ht
  obtain ⟨Ch, chOf, T, -⟩ := hf
  let F : Forms0 D u :=
    { atT := T.atT
      cls0 := T.cls 0 (Nat.zero_le _) (Or.inl rfl)
      val0 := T.val 0 (Nat.zero_le _) (Or.inl rfl)
      gl := T.gl
      gl_K := T.gl_K
      glev0 := T.glev0
      lv0 := T.lv 0 (Nat.zero_le _)
      fMe0 := T.fMe 0 (Nat.zero_le _) (Or.inl rfl)
      fv0 := T.fv 0 (Nat.zero_le _) (Or.inl rfl)
      up_natural_level_zero := T.upN 0 (Nat.zero_le _) (Or.inl rfl)
      down_natural_level_zero := T.dnN 0 (Nat.zero_le _) (Or.inl rfl)
      norm0 := T.norm 0 (Nat.zero_le _) (Or.inl rfl)
      bw0 := T.bw 0 (Nat.zero_le _) (Or.inl rfl) }
  obtain ⟨hU, hD, hE⟩ := hS D u F
  exact hecke_ramified_zero_of_same_place F hU hD hE (h6 D u F)
end Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
