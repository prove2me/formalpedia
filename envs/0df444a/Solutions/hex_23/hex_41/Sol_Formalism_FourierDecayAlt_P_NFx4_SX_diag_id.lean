-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.diag_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:22:28.042191+00:00
-- url     : https://prove2.me/submissions/1ef7cafd-d632-4e60-a1da-c50ba5e83ea8

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_f5.hex_ba.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_op_identity
import Theorems.hex_a3.hex_5b.Thm_P2M_Formalism_FourierDecayAlt_P_NFx4_SX_blk_12_21__ab114615d234
import Theorems.hex_40.hex_f4.Thm_P2M_Formalism_FourierDecayAlt_P_NFx4_SX_blk_21_12__39076bcdce81
import Theorems.hex_1f.hex_5d.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_rhs_diag
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (hND : ∀ m ∈ Icc 1 (P.k - 1), d.SS m * star (d.SS m) = d.κ fun ρ => ((M.NrmDown P m ρ : ℝ) : ℂ))
    (hR : ∀ u v : ℂ, (u - v) • (d.QQ u 0 1 * d.QQ v 1 0 - d.QQ v 1 0 * d.QQ u 0 1) =
      d.QQ u 1 1 * d.QQ v 0 0 - d.QQ v 1 1 * d.QQ u 0 0) (ρ : M.Ty P) (u v : ℂ) :
    ((u - v) * M.xC P ρ u * M.xC P ρ v) • ((d.L.GG * d.L.GG * (d.L.nabs * d.L.nab - d.L.nab * d.L.nabs) +
      (1 + u + v) • (d.L.ζ * d.L.ζb - d.L.GG)) * Pj d.κ ρ) = Cf ρ u v • Pj d.κ ρ := by
  have e := congrArg (fun X => Pj d.κ ρ * X * Pj d.κ ρ) (hR u v)
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul] at e
  rw [blk_12_21' hd, blk_21_12' hd hND, rhs_diag hd, rhs_diag hd] at e
  have hop := congrArg (· * Pj d.κ ρ) (op_identity d.L u v)
  simp only [sub_mul, smul_mul_assoc, add_mul, mul_sub] at hop
  unfold Cf
  simp only [add_mul, sub_mul, mul_sub, smul_mul_assoc]
  linear_combination (norm := module) e - (M.xC P ρ u * M.xC P ρ v) • hop
end Formalism.FourierDecayAlt.P.NFx4.SX
