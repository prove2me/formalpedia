-- Prove2me | solution 1 for GlobalTheory.Unf.LinkPoint.gram_zEll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T20:57:41.508466+00:00
-- url     : https://prove2.me/submissions/b16528eb-899e-4378-8ee4-dd4f824fd671

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_1f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiActionsMatchThroughLinkMap
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_ac.hex_d9.Thm_GlobalTheory_MixPer_ratV_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.LinkPoint
variable {D : D7}
namespace GlobalTheory.Unf.LinkPoint
theorem _root_.solution (T : HSp D) (ρ : ℕ) (z : Fin T.rank → D.host.E) :
    adj (zEll T ρ z) ⬝ (gA T ⬝ zEll T ρ z) =
      incA D (star z ⬝ᵥ T.gram *ᵥ z) • vecMulVec (fun i => cA D (ell D ρ i)) (ell D ρ) := by
  have h1 : adj (zEll T ρ z) = vecMulVec (fun i => cA D (ell D ρ i)) (ratV (star z)) := by
    funext i j
    change cA D (incA D (z j) * ell D ρ i) = cA D (ell D ρ i) * incA D (star (z j))
    rw [map_mul, GlobalTheory.DualPairCheck.cA_incA, mul_comm]
  have h2 : ratV (star z) ⬝ᵥ ratV (T.gram *ᵥ z) = incA D (star z ⬝ᵥ T.gram *ᵥ z) :=
    (RingHom.map_dotProduct (incA D) _ _).symm
  rw [h1, zEll, Matrix.mul_vecMulVec, gA, ← ratV_mulVec, Matrix.vecMulVec_mul_vecMulVec, h2, Matrix.vecMulVec_smul]
end GlobalTheory.Unf.LinkPoint
