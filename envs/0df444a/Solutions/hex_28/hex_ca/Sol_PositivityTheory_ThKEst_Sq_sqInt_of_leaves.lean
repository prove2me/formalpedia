-- Prove2me | solution 1 for PositivityTheory.ThKEst.Sq.sqInt_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:04:10.730912+00:00
-- url     : https://prove2.me/submissions/0f7acac3-1058-45d5-baf2-50bee7c9126b

import Definitions.hex_32.hex_7c.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableOfLatticeTorus
import Definitions.hex_10.hex_ef.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_TriplePairHolds
import Theorems.hex_95.hex_23.Thm_PositivityTheory_ThKEst_Sq_sqInt_of
import Theorems.hex_bc.hex_fa.Thm_PositivityTheory_ThKEst_Sq_square_integrable_of_lattice_torus
import Theorems.hex_80.hex_f4.Thm_PositivityTheory_ThKEst_Sq_square_integrable_orthogonal_case
import Theorems.hex_a0.hex_24.Thm_PositivityTheory_ThKEst_Sq_triplePair_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sq
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (hTh : ThetaBasic) (hG : GrpTop) (hE : EpsOf) (hS : SiegelAll) (hA : SqAll) (hO : SqSo) (hF : SoFin)
    (hC : LatCpt) (hT : LatTor) (hL : LatFull) : SqInt := by
  exact sqInt_of triplePair_holds (square_integrable_of_lattice_torus hG hE hS hTh hA hF hC hT) (square_integrable_orthogonal_case hG hE hS hTh hO hF hC hL)
