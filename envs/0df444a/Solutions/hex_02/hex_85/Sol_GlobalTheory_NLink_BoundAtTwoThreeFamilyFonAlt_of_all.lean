-- Prove2me | solution 1 for GlobalTheory.NLink.BoundAtTwoThreeFamilyFonAlt.of_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:16:56.643059+00:00
-- url     : https://prove2.me/submissions/285a0a24-2a08-49ad-88a7-b1a7258ca159

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_c8.hex_26.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NormChoiceFacts
import Definitions.hex_8a.hex_d9.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LocalGlobalCompatibility
import Definitions.hex_9f.hex_7c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_BoundAtTwoThreeFamilyFon
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.NLink
variable {D : D7}
namespace GlobalTheory.NLink
namespace BoundAtTwoThreeFamilyFonAlt
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (h : BoundAtTwoThreeFamily Fm) : _root_.GlobalTheory.NLink.BoundAtTwoThreeFamilyFonAlt Fm := by
  obtain ⟨C, x0, h⟩ := h
  exact ⟨C, x0, fun x hx0 _ i _ _ _ X _ S => h x hx0 i S.sha X.r X.ρ S.canon.fam S.kill⟩
end BoundAtTwoThreeFamilyFonAlt
end GlobalTheory.NLink
