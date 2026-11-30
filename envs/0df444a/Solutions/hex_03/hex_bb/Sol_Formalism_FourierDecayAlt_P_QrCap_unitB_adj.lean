-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.unitB_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:46:36.750707+00:00
-- url     : https://prove2.me/submissions/043c9802-c9e4-4515-80ed-7c66ee4f2222

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_93.hex_62.Thm_Formalism_FourierDecayAlt_P_Qx2_herm_star
import Theorems.hex_19.hex_9c.Thm_Formalism_FourierDecayAlt_P_Qx2_hpk_inv
import Theorems.hex_e8.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx3_hpk_inv
import Theorems.hex_ed.hex_97.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_bvec_right
import Theorems.hex_cb.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx8_unitB_mulVec
import Theorems.hex_7f.hex_75.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_mat_ext_b
import Theorems.hex_91.hex_f7.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_star
import Theorems.hex_ae.hex_fe.Thm_Formalism_FourierDecayAlt_Q_EabLie_hpk_inv
import Theorems.hex_d3.hex_94.Thm_Formalism_FourierDecayAlt_Q_QRR_hpk_inv
import Theorems.hex_45.hex_d3.Thm_Formalism_FourierDecayAlt_Q_TInvW_hpk_inv
import Theorems.hex_5e.hex_35.Thm_Formalism_FourierDecayAlt_Q_TPresLie_hpk_inv
import Theorems.hex_5f.hex_c2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution {m : ℕ} (Bs : Fin m → Fin (2 * r + k + 1) → ℂ) (a b : Fin m) :
    (Hpk k r)⁻¹ * (unitB (Hpk k r) Bs a b)ᴴ * Hpk k r = unitB (Hpk k r) Bs b a := by
  apply SkewHermitianParts.mat_ext_b
  intro p
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Qx8.unitB_mulVec]
  have h1 : (unitB (Hpk k r) Bs a b)ᴴ *ᵥ (Hpk k r *ᵥ bvec p) =
      herm (Hpk k r) (bvec p) (Bs a) • (Hpk k r *ᵥ Bs b) := by
    funext q
    have e1 : ((unitB (Hpk k r) Bs a b)ᴴ *ᵥ (Hpk k r *ᵥ bvec p)) q =
        star (herm (Hpk k r) (bvec q) (Bs b)) * (star (Bs a) ⬝ᵥ (Hpk k r *ᵥ bvec p)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, unitB, Matrix.of_apply, star_mul',
        Pi.star_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [e1, Qx2.herm_star, Qx8.herm_bvec_right, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [h1, Qx8.hpk_inv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, WeylGroupFacts.hpk_sq, Matrix.one_mulVec]
end Formalism.FourierDecayAlt.P.QrCap
