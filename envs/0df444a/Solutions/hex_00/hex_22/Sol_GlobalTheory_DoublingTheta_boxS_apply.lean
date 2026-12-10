-- Prove2me | solution 1 for GlobalTheory.DoublingTheta.boxS_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:48:40.467655+00:00
-- url     : https://prove2.me/submissions/169219fa-60c3-44fd-964f-a6cc232e597c

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_8f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaTensorRuleOrthogonalSumSourceStatement
import Definitions.hex_cd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunctionDoublingSeesawOfStandardCharStatement
import Definitions.hex_40.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsConjugateWeilDatumHermitianSpaceNegStatement
import Definitions.hex_b5.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingMapThetaIdentityAnyWeilData
import Theorems.hex_b3.hex_e3.Thm_GlobalTheory_DoublingTheta_sumDec_jA
import Theorems.hex_df.hex_96.Thm_GlobalTheory_DoublingTheta_sumDec_jB
import Theorems.hex_d1.hex_39.Thm_GlobalTheory_MixModel_OrthDec_resS_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause resL resR)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open GlobalTheory GlobalTheory.DoublingTheta
variable {D : D7}
namespace GlobalTheory.DoublingTheta
theorem _root_.solution (A B : HSp D) (f : WO A B → ℂ) (f' : WO (negSp A) B → ℂ) (x : WO (dblSp A) B) :
    (sumDec A (negSp A)).boxS B f f' x = f (resL A B x) * f' (resR A B x) := by
  rw [GlobalTheory.MixModel.OrthDec.boxS, GlobalTheory.MixModel.OrthDec.resS_apply, sumDec_jA, sumDec_jB]
  exact congrArg₂ (· * ·) (congrArg f (mul_inL x)) (congrArg f' (mul_inR x))
end GlobalTheory.DoublingTheta
