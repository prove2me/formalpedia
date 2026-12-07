-- Prove2me | solution 1 for GlobalTheory.NRows.Model.baseChange_preserves_unitary_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:03:31.278056+00:00
-- url     : https://prove2.me/submissions/5aea4803-f819-4e37-b8fa-328c001548c7

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_8c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TPeriodInt
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondOfDefinite
import Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve
import Theorems.hex_93.hex_36.Thm_GlobalTheory_NRows_Model_lamLoc
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_63.hex_39.Thm_Formalism_MainNotions_N_base_change_automorphic_of
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_NRows_Inputs_bc
import Theorems.hex_9a.hex_c9.Thm_GlobalTheory_NRows_Inputs_c1
import Theorems.hex_a3.hex_13.Thm_GlobalTheory_NRows_Inputs_hypO
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.RowCopy
namespace GlobalTheory.NRows.Model
theorem _root_.solution {hL : GlobalTheory.Published.LocalLanglandsGL} {D : D7} (h : PartsGive D) (I : Inputs hL D) (a : RowsA D) (b : RowsB D) :
    SumRepresentations.Conclusion1 D :=
  h ⟨⟨a.tie0, I.hypO, base_change_automorphic_of D I.bc I.c1, a.a2, b.a3, b.a4, a.a5⟩, a.temp⟩ a.tieLab b.rowSize a.hecke
    (lamLoc I.lam) b.thetaOne a.g4p
end GlobalTheory.NRows.Model
