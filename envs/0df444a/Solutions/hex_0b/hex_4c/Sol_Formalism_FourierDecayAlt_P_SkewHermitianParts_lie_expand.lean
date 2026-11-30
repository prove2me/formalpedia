-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SkewHermitianParts.lie_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:00:24.967055+00:00
-- url     : https://prove2.me/submissions/da222ed5-24ad-4231-8538-a72d3059353b

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Theorems.hex_df.hex_11.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_herm_zero_right
import Theorems.hex_9e.hex_70.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_skew
import Theorems.hex_62.hex_6a.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_lie_inWb
import Theorems.hex_4b.hex_ca.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_complete
import Theorems.hex_7f.hex_75.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_mat_ext_b
import Theorems.hex_be.hex_f0.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_pos_cases
import Theorems.hex_7c.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_orth_e
import Theorems.hex_cb.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx8_unitB_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.SkewHermitianParts
open AnisotropicColumnSums
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.SkewHermitianParts
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {Bs : Fin k → Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    (hzz : herm (Hpk k r) z z ≠ 0) (hB : IsFrameOf k r [z] Bs) {X : Mx k r} (hX : InLieW k r z X) :
    X = ∑ a, ∑ b, herm (Hpk k r) (X *ᵥ Bs b) (Bs a) • unitB (Hpk k r) Bs a b := by
  have hR : ∀ v, (∑ a, ∑ b, herm (Hpk k r) (X *ᵥ Bs b) (Bs a) • unitB (Hpk k r) Bs a b) *ᵥ v =
      ∑ a, ∑ b, (herm (Hpk k r) (X *ᵥ Bs b) (Bs a) * herm (Hpk k r) v (Bs b)) • Bs a := by
    intro v
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mulVec, Qx8.unitB_mulVec, smul_smul]
  have hW : ∀ v, inWb k r v → X *ᵥ v =
      ∑ a, ∑ b, (herm (Hpk k r) (X *ᵥ Bs b) (Bs a) * herm (Hpk k r) v (Bs b)) • Bs a := by
    intro v hv
    have e1 : X *ᵥ v = ∑ b, herm (Hpk k r) v (Bs b) • (X *ᵥ Bs b) := by
      conv_lhs => rw [complete hz hzz hB hv]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hX.2, smul_zero, add_zero, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul]
    have e2 : ∀ b, X *ᵥ Bs b = ∑ a, herm (Hpk k r) (X *ᵥ Bs b) (Bs a) • Bs a := by
      intro b
      conv_lhs => rw [complete hz hzz hB (lie_inWb hX.1 (Bs b))]
      rw [skew hX.1.1 (Bs b) z, hX.2, herm_zero_right]
      simp
    rw [e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_lhs => rw [e2 b]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, mul_comm (herm (Hpk k r) v (Bs b))]
  apply mat_ext_b
  intro p
  rw [hR]
  rcases pos_cases p with ⟨c, rfl⟩ | ⟨c, rfl⟩ | hp
  · rw [(hX.1.2 c (by simp)).1]
    symm
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [(Qx8.orth_e (hB.1 b) c).1, mul_zero, zero_smul]
  · rw [(hX.1.2 c (by simp)).2]
    symm
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [(Qx8.orth_e (hB.1 b) c).2, mul_zero, zero_smul]
  · exact hW _ hp
end Formalism.FourierDecayAlt.P.SkewHermitianParts
