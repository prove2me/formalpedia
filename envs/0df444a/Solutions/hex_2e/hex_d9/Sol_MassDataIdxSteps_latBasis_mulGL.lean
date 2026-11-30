-- Prove2me | solution 1 for MassDataIdxSteps.latBasis_mulGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:47.658134+00:00
-- url     : https://prove2.me/submissions/113760d1-0bdd-41ee-a008-4c2cc8ecfe20

import Definitions.hex_ff.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ExistsGlOfLeftInv
import Definitions.hex_f7.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FrAIntReindex
import Definitions.hex_eb.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsMulGL
import Theorems.hex_87.hex_e8.Thm_MassDataIdxAdA_intVec_inv_iff
import Theorems.hex_75.hex_04.Thm_MassDataIdxAdA_intVec_tr_iff
import Theorems.hex_e4.hex_a0.Thm_MassDataIdxSteps_firstCoords_mul_GL
import Theorems.hex_d7.hex_16.Thm_MassDataIdxSteps_secondCoords_mul_GL
import Theorems.hex_11.hex_be.Thm_MassDataIdxSteps_latBasis_of_crd
import Theorems.hex_db.hex_ab.Thm_MassDataIdxSteps_latCrd_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))
namespace MassDataIdxSteps
theorem _root_.solution (hL : LatBasis X p θ (reindex₂ X p Q)) (c : GL (IdxD D) (OvA X p)) :
    LatBasis X p θ (reindex₂ X p (Q * glK (OvA X p) c)) := by
  apply latBasis_of_crd
  intro x
  rw [latCrd_of X p θ Q hL x]
  unfold IntVec
  rw [firstCoords_mul_GL, secondCoords_mul_GL, intVec_inv_iff, intVec_tr_iff]
end MassDataIdxSteps
