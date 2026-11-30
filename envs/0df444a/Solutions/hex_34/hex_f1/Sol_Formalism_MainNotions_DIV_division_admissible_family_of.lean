-- Prove2me | solution 1 for Formalism.MainNotions.DIV.division_admissible_family_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:25:54.318156+00:00
-- url     : https://prove2.me/submissions/11f44096-8d15-4f7c-8d47-0aee4975f4cb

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
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_DIV_division_admissible_of_inputs
import Theorems.hex_bb.hex_1d.Thm_Formalism_MainNotions_DIV_theorem_zero_admissible_family_of
import Theorems.hex_c6.hex_8a.Thm_Formalism_MainNotions_DIV_jet_admissible_family_of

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
  (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch)
namespace Formalism.MainNotions.DIV
theorem _root_.solution (H : WeightAlgebra.KHyp) (C2h A2 CR CRd : ℝ)
    (h8 : ThetaNormsAndLinks.ConclusionOnFamily Fm XF H C2h A2 CR CRd)
    (h66 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ModuliIntegralCharts.LinkConditions (Fm.D x i) (XF x hx i).P6)
    (h08 : WeightAlgebra.ConclusionF1 Fm (fun x hx i => (XF x hx i).B) (fun x hx i => (XF x hx i).P6)
      (fun x hx i => (XF x hx i).W) H C2h A2 CR)
    (unit_twist_local_clauses_family : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      LiftErrorLocal.adm7 (Fm.D x i) (XF x hx i) ∧ LiftErrorLocal.adm8 (Fm.D x i) (XF x hx i) ∧ LiftErrorLocal.adm9 (Fm.D x i) (XF x hx i) ∧
        LiftErrorLocal.adm12 (Fm.D x i)) :
    LiftErrorLocal.AdmF Fm XF H C2h A2 CR CRd := by
  obtain ⟨xa, h8⟩ := h8
  obtain ⟨xb, h08⟩ := theorem_zero_admissible_family_of Fm XF H C2h A2 CR h08
  obtain ⟨xc, unit_twist_local_clauses_family⟩ := unit_twist_local_clauses_family
  refine ⟨max xa (max xb xc), fun x hx h0 i => ?_⟩
  have ha : xa ≤ x := le_trans (le_max_left _ _) h0
  have hb : xb ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h0
  have hc : xc ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h0
  obtain ⟨a7, a8, a9, a12⟩ := unit_twist_local_clauses_family x hx hc i
  exact division_admissible_of_inputs _ _ _ H C2h A2 CR _ CRd (h8 x hx ha i) (jet_admissible_family_of Fm XF h66 x hx i) (h08 x hx hb i) a7 a8 a9 a12
end Formalism.MainNotions.DIV
