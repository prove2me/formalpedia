-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice.packet_statement_of_surjection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T04:49:02.812303+00:00
-- url     : https://prove2.me/submissions/de9dc88a-c239-4705-ad5f-06e97ac91fc8

import Definitions.hex_09.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_ConcTop
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassItems
import Definitions.hex_17.hex_86.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LocalEndomorphismContinuous
import Definitions.hex_4e.hex_bf.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountRec
import Definitions.hex_73.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfGenusClasses
import Theorems.hex_30.hex_5a.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ClosedKudlaFamilyStandardLattice_packet_statement_of_named
import Theorems.hex_f5.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ClosedKudlaFamilyStandardLattice_rowRec_of_all
import Theorems.hex_1a.hex_c3.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ClosedKudlaFamilyStandardLattice_rowCount_of_clsTie
import Theorems.hex_a8.hex_3e.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_classMass_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.ConcTop
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
theorem _root_.solution (𝒞 : FamClass) (C3 : ℝ) (hC3 : 1 ≤ C3)
    (hR : RowReal 𝒞) (hW : WeilSiegelCM) (hV : RowRec 𝒞 VolSigIndep)
    (hLG : ClassSteps.LatGenus) (hSS : PI.UnitaryGroupMassFormula.UJClassMass.SurjStep)
    (hHC : RowRec 𝒞 HCFormalDegree) (hL : RowRec 𝒞 LandherrSig)
    (hG : RowRec 𝒞 GenusMassStd) (hX : RowClsTie 𝒞) : ClosedKudlaFamilyStandardLattice 𝒞 C3 :=
  packet_statement_of_named 𝒞 C3 hC3 hR hW hV (rowRec_of_all (classMass_of_steps hLG hSS) hR) hHC hL hG (rowCount_of_clsTie hX)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
