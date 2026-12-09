-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ndM_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:38:19.523906+00:00
-- url     : https://prove2.me/submissions/6941385f-e239-4e53-8016-22bc22d59967

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Theorems.hex_27.hex_14.Thm_Formalism_MainNotions_ColumnSystems_Pf_wN_pos
import Theorems.hex_bb.hex_51.Thm_Formalism_MainNotions_ColumnSystems_Pf_wN_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (m : MonH X) : ndM X m = Finsupp.weight (wN X) m := by
  classical
  unfold ndM degUS
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : (v.1.2 = true ∧ 1 ≤ v.2.val) ∨ (v.1.2 = false ∧ v.2.val < 1)
  · have h' : ((hhLetters X.TT).vec v.1 = true ∧ 1 ≤ v.2.val) ∨ ((hhLetters X.TT).vec v.1 = false ∧ v.2.val < 1) := h
    rw [if_pos h', wN_pos h, smul_eq_mul, mul_one]
  · have h' : ¬ (((hhLetters X.TT).vec v.1 = true ∧ 1 ≤ v.2.val) ∨ ((hhLetters X.TT).vec v.1 = false ∧ v.2.val < 1)) := h
    rw [if_neg h', wN_neg h, smul_eq_mul, mul_zero]
end Formalism.MainNotions.ColumnSystems.Pf
