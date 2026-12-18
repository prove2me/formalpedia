-- Prove2me | solution 1 for GlobalTheory.AscFin.DualParts.hermitian_form_extension_first_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:31:46.428394+00:00
-- url     : https://prove2.me/submissions/c56c61b2-efeb-426f-b989-036c500d69ba

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_79.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapPreservesVacuumProof
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_fd.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselPiecesMutualAnnihilators
import Theorems.hex_23.hex_35.Thm_GlobalTheory_AscFin_DualParts_pairS_zero_left
import Theorems.hex_ea.hex_ec.Thm_GlobalTheory_AscFin_DualParts_hO_incX_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.DualParts
open GlobalTheory.MixModel.HypDec
variable {D : D7}
variable {V V₀ W W₀ : HSp D} {ρ σ : ℕ} (dV : HypDec V V₀ ρ) (dW : HypDec W W₀ σ)
namespace GlobalTheory.AscFin.DualParts
theorem _root_.solution (ξ : Mx D σ V₀.rank) (u : WO V W) :
    hO V W (dV.ext0 W (dW.incX V₀ ξ)) u = hO V₀ W (dW.incX V₀ ξ) (dW.incY V₀ (dW.pY * (u * dV.j0))) := by
  have e1 : dV.ext0 W (dW.incX V₀ ξ) * dV.jX = 0 := by
    rw [matrixExtendByZero_apply, Matrix.mul_assoc, p0_jX, Matrix.mul_zero]
  have e2 : dV.ext0 W (dW.incX V₀ ξ) * dV.jY = 0 := by
    rw [matrixExtendByZero_apply, Matrix.mul_assoc, p0_jY, Matrix.mul_zero]
  have e3 : dV.ext0 W (dW.incX V₀ ξ) * dV.j0 = dW.incX V₀ ξ := by
    rw [matrixExtendByZero_apply, Matrix.mul_assoc, p0_j0, Matrix.mul_one]
  have f3 : dW.pY * dW.incY V₀ (dW.pY * (u * dV.j0)) = dW.pY * (u * dV.j0) := by
    rw [incY_apply, ← Matrix.mul_assoc, pY_jY, Matrix.one_mul]
  rw [dV.hO_coordS, e1, e2, e3, pairS_zero_left, pairS_zero_left, zero_add, add_zero, hO_incX_eq, hO_incX_eq, f3]
end GlobalTheory.AscFin.DualParts
