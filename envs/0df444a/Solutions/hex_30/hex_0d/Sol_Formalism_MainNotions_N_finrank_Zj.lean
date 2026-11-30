-- Prove2me | solution 1 for Formalism.MainNotions.N.finrank_Zj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:44:09.397055+00:00
-- url     : https://prove2.me/submissions/cea40f09-4eb5-4300-baf8-7c0c6f1ea9a9

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_9f.hex_be.Thm_Formalism_MainNotions_N_thetaT_injective
import Theorems.hex_06.hex_2a.Thm_Formalism_MainNotions_N_finrank_Mj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (X : DivX D) (hR : DV.MjRank D X) (μ : D.what₂.Tup) (j : ℕ)
    (hj : j ∈ SizeData₂.lifts D) (hI : DirectSum.IsInternal (D.what₂.isot j)) (h : ThetaScalarNonzero D μ j) :
    Module.finrank ℂ (D.what₂.Zj μ j) = D.what₂.D0 := by
  have hinj := thetaT_injective D μ j hI h
  unfold Rows.Data.Zj
  rw [LinearMap.finrank_range_of_inj hinj]
  exact finrank_Mj D X hR j hj
end Formalism.MainNotions.N
