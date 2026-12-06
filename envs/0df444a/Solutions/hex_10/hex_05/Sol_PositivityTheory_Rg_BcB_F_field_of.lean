-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.field_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:02:50.353999+00:00
-- url     : https://prove2.me/submissions/e98d76c5-78e1-437d-a1ad-2795c7e8d855

import Mathlib
import Definitions.hex_df.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_BaseChangeIsobaricOf
import Definitions.hex_a4.hex_fc.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_Clause3Asc
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_a8.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_GalStepOfHyp
import Theorems.hex_7c.hex_a2.Thm_PositivityTheory_Rg_BcB_F_stringCsd_of
import Theorems.hex_6b.hex_a6.Thm_PositivityTheory_Rg_BcB_F_rigid_of
import Theorems.hex_0d.hex_48.Thm_PositivityTheory_Rg_BcB_F_runSplit_of
import Theorems.hex_c9.hex_1b.Thm_PositivityTheory_Rg_BcB_F_runInert_of
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9d.hex_5c.Thm_PositivityTheory_Rg_BcB_baseChangeIsobaric_of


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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F
theorem _root_.solution (h75 : GlobalTheory.Published.GaloisRepOfPolarizedPair) (hW : WeightEx) (h0 : RegPart) (h1 : Strings) (h2 : CuspCsd)
    (h3 : AscIso) (h4 : ThetaAsc) (hT : ThetaOfCsd) (hS : SplitSat) (hG : GalStepOfHyp) (hL : LocRigid) (hP : PermSub) (hQ : PermSat)
    (hA : PreSplit) (hB : PreInert) : GlobalTheory.Published.BaseChangeIsobaric :=
  baseChangeIsobaric_of (runSplit_of hW h0 h1 h2 (stringCsd_of h3 h4) hA)
    (runInert_of hW h0 h1 h2 (stringCsd_of h3 h4) hB) (rigid_of hW hT hS (hG h75) hL hP hQ)
end PositivityTheory.Rg.BcB.F
