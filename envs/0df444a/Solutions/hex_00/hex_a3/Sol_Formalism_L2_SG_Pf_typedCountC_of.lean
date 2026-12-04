-- Prove2me | solution 1 for Formalism.L2.SG.Pf.typedCountC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:18:25.285951+00:00
-- url     : https://prove2.me/submissions/229e4844-8c7e-41ea-9b7a-56b443dc98f2

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_e6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentBlockMeasure
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b2.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfA
import Definitions.hex_70.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfB
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Theorems.hex_89.hex_99.Thm_Formalism_L2_SG_Pf_RowDictPf_f_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.MainEqCut
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hS : Formalism.L2.SG.Pf.SatGramLoc.SplitPrimeLoc) (hRC : Formalism.L2.SG.Pf.SatGramLoc.RedCore) :
    TypedCountC := by
  intro D X Y _ i
  rw [Formalism.L2.SG.Pf.SatGram.typed_count' (X := X) hS hRC Y.TR i]
  have h := Formalism.L2.SG.Pf.RowDictPf.f_eq X
  unfold Formalism.MainNotions.S.AutInst.f at h
  exact h
end Formalism.L2.SG.Pf
