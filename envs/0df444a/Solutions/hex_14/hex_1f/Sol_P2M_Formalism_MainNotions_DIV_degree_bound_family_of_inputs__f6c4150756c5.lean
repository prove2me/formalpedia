-- Prove2me | solution 1 for P2M_Formalism_MainNotions_DIV_degree_bound_family_of_inputs__f6c4150756c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:39:00.619519+00:00
-- url     : https://prove2.me/submissions/231db6ec-f695-4f1d-a77a-8cdc6506b785

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_9a.hex_67.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NoBoundaryComponentOfAbelianAtGenericPoints
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
import Definitions.hex_38.hex_2f.Def_Formalism_SharpRestriction_Divisibility_IsotypicCorollary
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Theorems.hex_26.hex_f2.Thm_Formalism_MainNotions_DIV_degree_bound_family_of_inputs
import Theorems.hex_2a.hex_13.Thm_Formalism_MainNotions_DIV_CutKapD_kappa_degree_bound_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} (Fm : FamP eps)
variable (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch)
  (ZF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaNormsAndLinks.Loc8 (XF x hx i))
  (YF : BoundaryLocalData.ProvF Fm (fun x hx i => (XF x hx i).P6))
namespace Formalism.MainNotions.DIV
theorem _root_.solution (C1 C2 C3 : ℝ)
    (sC : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.PropositionCStatement (Fm.D x i) (Fm.L x i) (Fm.ex x hx i).errX (XF x hx i) C1 C2 C3)
    (lv : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      ThetaNormsAndLinks.admissible_unitary_of_inputs (Fm.D x i) (XF x hx i) (ZF x hx i) ∧ ThetaNormsAndLinks.SandwichExists (Fm.D x i) (XF x hx i) ∧
        LiftErrorLocal.adm9 (Fm.D x i) (XF x hx i)) :
    ∃ CD x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      LiftErrorLocal.PropositionCLatticeBound (Fm.D x i) (Fm.L x i) (Fm.ex x hx i).errX C1 C2 ∧
        LiftErrorLocal.JetConsequence (Fm.D x i) (Fm.L x i) (Fm.ex x hx i).errX C1 C2 C3 ∧ LiftErrorLocal.ThetaAdjointPositiveScalar (Fm.D x i) (Fm.L x i) CD := by
  obtain ⟨CD, hD⟩ := CutKapD.kappa_degree_bound_holds
  exact ⟨CD, degree_bound_family_of_inputs Fm XF ZF C1 C2 C3 CD sC (fun x i => hD (Fm.D x i) (Fm.L x i)) lv⟩
end Formalism.MainNotions.DIV
