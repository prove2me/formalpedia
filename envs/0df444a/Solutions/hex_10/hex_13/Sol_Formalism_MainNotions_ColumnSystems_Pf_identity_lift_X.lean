-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.identity_lift_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T20:37:34.80054+00:00
-- url     : https://prove2.me/submissions/eaa9ba71-3909-4c69-9ebd-2cd51573f5dc

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Theorems.hex_27.hex_14.Thm_Formalism_MainNotions_ColumnSystems_Pf_wN_pos
import Theorems.hex_bb.hex_51.Thm_Formalism_MainNotions_ColumnSystems_Pf_wN_neg
import Theorems.hex_96.hex_bb.Thm_Formalism_MainNotions_ColumnSystems_Pf_C_mul_eq_smul
import Theorems.hex_7f.hex_35.Thm_Formalism_MainNotions_ColumnSystems_Pf_liftSubst_one_hh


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
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (w : O) (v : VarH X) :
    lift1 X O w (MvPolynomial.X v) = (w ^ wN X v) • (MvPolynomial.X v : RHH O X) := by
  obtain ⟨x, b⟩ := v
  show liftSubst X.p X.n' O w 1 (hhLetters X.TT) 1 (MvPolynomial.X (x, b)) = _
  rw [liftSubst_one_hh]
  by_cases h : (x.2 = true ∧ 1 ≤ (b : ℕ)) ∨ (x.2 = false ∧ (b : ℕ) < 1)
  · rw [if_pos h, C_mul_eq_smul, wN_pos (v := (x, b)) h, pow_one]
  · rw [if_neg h, wN_neg (v := (x, b)) h, pow_zero, one_smul]
end Formalism.MainNotions.ColumnSystems.Pf
