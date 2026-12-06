-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Rig.B.inertSatEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:24:01.524478+00:00
-- url     : https://prove2.me/submissions/8b6023ae-c327-4857-a7da-da3f0249ffe1

import Mathlib
import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_StFull
import Definitions.hex_f8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehShapeIffOfDiscreteSpectrum
import Definitions.hex_d5.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LInertSatExb
import Theorems.hex_a7.hex_40.Thm_GlobalTheory_BcSpehCompare_exists_hasSatAt
import Theorems.hex_eb.hex_03.Thm_GlobalTheory_UnitaryBC_SatEx_exists_hasSatAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rig PositivityTheory.Rg.BcB.F.Rig.B
namespace PositivityTheory.Rg.BcB.F.Rig.B
theorem _root_.solution : InertSatEx := by
  intro E _ _ _ hE n π hπ w hw hu
  exact GlobalTheory.BcSpehCompare.exists_hasSatAt (fun v => hE v) hπ hw hu
end PositivityTheory.Rg.BcB.F.Rig.B
