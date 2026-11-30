-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.norm_perp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:38:43.521785+00:00
-- url     : https://prove2.me/submissions/796fd30d-ea65-442d-a4b1-6fcbc0115e91

import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Theorems.hex_c5.hex_dc.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_add_left
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_smul_left
import Theorems.hex_fb.hex_5f.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_symm
import Theorems.hex_20.hex_2b.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_expand
import Theorems.hex_3c.hex_b1.Thm_Formalism_FourierDecayAlt_P5_HerB_hpk_herm
import Theorems.hex_12.hex_c2.Thm_Formalism_FourierDecayAlt_P5_HerB_inWb_add
import Theorems.hex_b9.hex_52.Thm_Formalism_FourierDecayAlt_P5_HerB_inWb_smul
import Theorems.hex_d9.hex_66.Thm_Formalism_FourierDecayAlt_P5_HerB_perp_nonneg
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx3_hpk_herm
import Theorems.hex_ad.hex_fb.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_add
import Theorems.hex_ed.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_smul
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_f0.hex_77.Thm_Formalism_FourierDecayAlt_P_Ux10_hpk_herm
import Theorems.hex_7d.hex_eb.Thm_Formalism_FourierDecayAlt_P_Ux3_hpk_herm
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution {b u v : Fin (2 * r + k + 1) → ℂ} (hb : inWb k r b) (hbn : (herm (Hpk k r) b b).re < 0)
    (hu : inWb k r u) (hv : inWb k r v) (hub : herm (Hpk k r) u b = 0) (hvb : herm (Hpk k r) v b = 0) :
    ‖herm (Hpk k r) u v‖ ≤ (herm (Hpk k r) u u).re + (herm (Hpk k r) v v).re := by
  set H := Hpk k r
  have hvu : herm H v u = star (herm H u v) := hb_symm H (hpk_herm k r) u v
  have key : ∀ s : ℂ, s * star s = 1 →
      0 ≤ (herm H u u).re + (herm H v v).re + (star s * herm H u v + s * star (herm H u v)).re := by
    intro s hs
    have hw : inWb k r (u + s • v) := inWb_add hu (inWb_smul s hv)
    have hwb : herm H (u + s • v) b = 0 := by rw [hb_add_left, hb_smul_left, hub, hvb]; ring
    have h0 := perp_nonneg hb hbn hw hwb
    rw [hb_expand, hvu, hs, one_mul] at h0
    simp only [Complex.add_re] at h0 ⊢
    linarith
  set X := herm H u v
  have k1 := key 1 (by simp)
  have k2 := key (-1) (by simp)
  have k3 := key Complex.I (by simp [Complex.star_def])
  have k4 := key (-Complex.I) (by simp [Complex.star_def])
  simp only [Complex.star_def, map_one, map_neg, Complex.conj_I, one_mul, neg_mul, neg_neg, Complex.add_re,
    Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, zero_mul,
    one_mul, sub_zero, zero_sub, mul_neg, neg_zero] at k1 k2 k3 k4
  have hre : |X.re| ≤ ((herm H u u).re + (herm H v v).re) / 2 := by
    rw [abs_le]; constructor <;> linarith
  have him : |X.im| ≤ ((herm H u u).re + (herm H v v).re) / 2 := by
    rw [abs_le]; constructor <;> linarith
  calc ‖X‖ ≤ |X.re| + |X.im| := Complex.norm_le_abs_re_add_abs_im X
    _ ≤ _ := by linarith
end Formalism.FourierDecayAlt.P5.HerB
