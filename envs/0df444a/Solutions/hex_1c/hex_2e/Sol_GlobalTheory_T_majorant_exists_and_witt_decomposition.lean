-- Prove2me | solution 1 for GlobalTheory.T.majorant_exists_and_witt_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:58:49.490487+00:00
-- url     : https://prove2.me/submissions/fe58f9d3-f1c8-48da-8fdd-34c1b194acba

import Mathlib
import Definitions.hex_27.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MajorantExistsAndWittDecomposition
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_9a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MajorantExistsAndWittDecompositionStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_3f.hex_a2.Thm_GlobalTheory_Core_Rk_WittDec_maj_and_witt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (W : HSp D), HSpace.SigOK W → (∃ b : GL (Fin W.rank) (AE D), IsMaj W b) ∧ (IsAniso W ∨ ∃ (W₀ : HSp D) (r' : ℕ) (_ : HypDec W W₀ r'), IsAniso W₀ ∧ 0 < r') := by
  first | exact @GlobalTheory.Core.Rk.WittDec.maj_and_witt | exact GlobalTheory.Core.Rk.WittDec.maj_and_witt | (intros; apply GlobalTheory.Core.Rk.WittDec.maj_and_witt <;> assumption)
end _root_.GlobalTheory.T
