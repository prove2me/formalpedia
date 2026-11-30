-- Prove2me | solution 1 for PositivityTheory.PfBern.Assembly.subProj_subIncl_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:58:44.333175+00:00
-- url     : https://prove2.me/submissions/82193104-636a-4e20-9f5e-806c9e1c8b84

import Mathlib
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_dd.hex_db.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_RightWhit
import Definitions.hex_d5.hex_b8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_HighestDerivProd
import Definitions.hex_30.hex_be.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_TwKerLeComapOf
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Assembly
variable {G : Type} [Group G] {X D A B Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup Z] [Module ℂ Z]
namespace PositivityTheory.PfBern.Assembly
theorem _root_.solution {ρ : Representation ℂ G X} (S T : Subrepresentation ρ)
    (hc : IsCompl S.toSubmodule T.toSubmodule) (x : S.toSubmodule) : subProj S T hc (subIncl S x) = 0 :=
  Submodule.projectionOnto_apply_of_mem_right hc.symm x.2
end PositivityTheory.PfBern.Assembly
