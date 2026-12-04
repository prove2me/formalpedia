-- Prove2me | solution 1 for Formalism.L2.Col.baseLb_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:51:34.948294+00:00
-- url     : https://prove2.me/submissions/f3071ec1-1822-4c52-a51a-547427ab6e13

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_aa.hex_87.Thm_Formalism_L2_Col_rlc_span_dualSet
import Theorems.hex_7e.hex_f8.Thm_Formalism_L2_Col_rlc_relIndex
import Theorems.hex_b8.hex_f5.Thm_Formalism_L2_Col_Deco_Ok_card_Lsh_quot_L


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution (hcj : ∀ P Q : ST, Q.1 ≠ conjPrime₂ P.1) :
    (baseLb E n ST).toAddSubgroup.relIndex
      (Submodule.span (𝓞 E) (Formalism.BasicNotions.dualSet (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) (baseLb E n ST))).toAddSubgroup =
      ∏ P : ST, Nat.card (𝓞 E ⧸ P.1.asIdeal) ^ 2 := by
  rw [rlc_span_dualSet, rlc_relIndex]
  exact (Deco.base_ok (E := E) (n := n) (ST := ST) (SG := ∅)).card_Lsh_quot_L hcj
end Formalism.L2.Col
