-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLR.pi_exp_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:03:09.514373+00:00
-- url     : https://prove2.me/submissions/c5619a2e-9f07-4397-bfc4-a6f2aff03308

import Definitions.hex_53.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLLieGrpGeo
import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_f1.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLLieGrp
import Theorems.hex_04.hex_59.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLG_sum_unitB
import Theorems.hex_cc.hex_f3.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_skew_of
import Theorems.hex_f6.hex_b8.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_ec_sum
import Theorems.hex_f4.hex_73.Thm_Formalism_FourierDecayAlt_P_QrD_frame_lie
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx3_hpk_herm
import Theorems.hex_ae.hex_02.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_dOp_zero
import Theorems.hex_53.hex_08.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_hpart1_skew
import Theorems.hex_74.hex_cb.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_hpart2_skew
import Theorems.hex_7f.hex_6a.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_inGl_zero
import Theorems.hex_76.hex_d4.Thm_Formalism_FourierDecayAlt_P_elementary_lie_elements
import Theorems.hex_9e.hex_df.Thm_Formalism_FourierDecayAlt_P_representation_exp
import Theorems.hex_0e.hex_2d.Thm_Formalism_FourierDecayAlt_Q_EabLie_hpart1_skew
import Theorems.hex_a7.hex_91.Thm_Formalism_FourierDecayAlt_Q_EabLie_hpart2_skew
import Theorems.hex_29.hex_77.Thm_Formalism_FourierDecayAlt_Q_TInvW_hpart1_skew
import Theorems.hex_46.hex_21.Thm_Formalism_FourierDecayAlt_Q_TInvW_hpart2_skew
import Theorems.hex_01.hex_cf.Thm_Formalism_FourierDecayAlt_Q_TPresLie_hpart1_skew
import Theorems.hex_12.hex_dd.Thm_Formalism_FourierDecayAlt_Q_TPresLie_hpart2_skew
import Theorems.hex_f7.hex_d7.Thm_QnYLeibnizW_hpart1_skew
import Theorems.hex_39.hex_1b.Thm_QnYLeibnizW_hpart2_skew


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLR
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLR
theorem _root_.solution {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)} (hπ : Qr.IsRepW k r z π) {m : ℕ}
    {Bs : Fin m → Fin (2 * r + k + 1) → ℂ} (hB : IsFrameOf k r [z] Bs) (B : Matrix (Fin m) (Fin m) ℂ)
    (hBs : Bᴴ = -B) :
    InLieW k r z (∑ p : Fin m × Fin m, B p.1 p.2 • unitB (Hpk k r) Bs p.1 p.2) ∧
    π (NormedSpace.exp (∑ p : Fin m × Fin m, B p.1 p.2 • unitB (Hpk k r) Bs p.1 p.2)) =
      NormedSpace.exp (∑ p : Fin m × Fin m, B p.1 p.2 • ecOp π (unitB (Hpk k r) Bs p.1 p.2)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ p : Fin m × Fin m, B p.1 p.2 • unitB (Hpk k r) Bs p.1 p.2 := ⟨_, rfl⟩
  rw [← hX]
  have hsk : Xᴴ * Hpk k r + Hpk k r * X = 0 := by
    rw [hX, ← KLG.sum_unitB]
    exact HermitianFormRankFour.skew_of Qx8.hpk_herm hBs
  have hs := HermitianFormSums.ec_sum elementary_lie_elements hπ Finset.univ (fun p : Fin m × Fin m => B p.1 p.2)
    (fun p => unitB (Hpk k r) Bs p.1 p.2) (fun p => frame_lie hB p.1 p.2) 0 (SkewHermitianParts.inGl_zero z)
  beta_reduce at hs
  rw [← hX] at hs
  have hL : InLieW k r z X := by
    have := hs.1.1
    rwa [SkewHermitianParts.hpart1_skew hsk] at this
  have he : ecOp π X = dOp π X := by
    unfold ecOp
    rw [SkewHermitianParts.hpart1_skew hsk, SkewHermitianParts.hpart2_skew hsk, SkewHermitianParts.dOp_zero, smul_zero, add_zero]
  refine ⟨hL, ?_⟩
  have h2 := representation_exp W k r z π hπ X hL 1
  simp only [Complex.ofReal_one, one_smul] at h2
  rw [h2, ← he, hs.2]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLR
