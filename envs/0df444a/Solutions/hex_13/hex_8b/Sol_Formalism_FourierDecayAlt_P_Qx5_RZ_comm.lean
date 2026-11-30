-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.RZ_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:43:07.169079+00:00
-- url     : https://prove2.me/submissions/29ad6d61-b529-44cf-8b43-a96b16350983

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_1e.hex_1f.Thm_Formalism_FourierDecayAlt_P_Qx5_lie_add
import Theorems.hex_25.hex_10.Thm_Formalism_FourierDecayAlt_P_Qx5_lie_sub
import Theorems.hex_57.hex_01.Thm_Formalism_FourierDecayAlt_P_Qx5_lie_bracket
import Theorems.hex_1f.hex_b9.Thm_Formalism_FourierDecayAlt_P_Qx5_rd_addX
import Theorems.hex_37.hex_cb.Thm_Formalism_FourierDecayAlt_P_Qx5_rd_subX
import Theorems.hex_13.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx5_rd_bracket
import Theorems.hex_5c.hex_e6.Thm_Formalism_FourierDecayAlt_P_Qx5_hpart_sum
import Theorems.hex_3b.hex_0c.Thm_Formalism_FourierDecayAlt_P_Qx5_hpart_unique
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_35.hex_53.Thm_Formalism_FourierDecayAlt_P_Qx2_rd_lin
import Theorems.hex_cf.hex_1b.Thm_Formalism_FourierDecayAlt_P_Qx2_rd_smooth
import Theorems.hex_86.hex_44.Thm_Formalism_REAL_commutator_complex_expand


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Qx2
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution {f : Mx k r → E} (hf : SmoothLev k r i D f) {g Z W : Mx k r} (hg : g ∈ Glev k r i ∩ D)
    (hZ : LieC k r i Z) (hW : LieC k r i W) :
    RZ (Hpk k r) Z (RZ (Hpk k r) W f) g - RZ (Hpk k r) W (RZ (Hpk k r) Z f) g = RZ (Hpk k r) (Z * W - W * Z) f g := by
  obtain ⟨hX1, hX2⟩ := hZ
  obtain ⟨hY1, hY2⟩ := hW
  have hEc : ∀ (Z' : Mx k r) (f' : Mx k r → E),
      RZ (Hpk k r) Z' f' g = RdV (hpart1 (Hpk k r) Z') f' g + Complex.I • RdV (hpart2 (Hpk k r) Z') f' g :=
    fun _ _ => rfl
  have hE : ∀ V, inLieLev k r i V → ∀ W' : Mx k r, LieC k r i W' →
      RdV V (RZ (Hpk k r) W' f) g =
        RdV V (RdV (hpart1 (Hpk k r) W') f) g + Complex.I • RdV V (RdV (hpart2 (Hpk k r) W') f) g :=
    fun V hV W' hW' => rd_lin (rd_smooth hf hW'.1) (rd_smooth hf hW'.2) Complex.I hg hV
  have hZW := commutator_complex_expand (hpart1 (Hpk k r) Z) (hpart2 (Hpk k r) Z) (hpart1 (Hpk k r) W) (hpart2 (Hpk k r) W)
  rw [hpart_sum, hpart_sum] at hZW
  have hP := lie_sub (lie_bracket hX1 hY1) (lie_bracket hX2 hY2)
  have hQ := lie_add (lie_bracket hX1 hY2) (lie_bracket hX2 hY1)
  obtain ⟨h1, h2⟩ := hpart_unique hP hQ
  rw [hEc Z, hEc W, hE _ hX1 _ ⟨hY1, hY2⟩, hE _ hX2 _ ⟨hY1, hY2⟩, hE _ hY1 _ ⟨hX1, hX2⟩, hE _ hY2 _ ⟨hX1, hX2⟩, hZW, hEc,
    h1, h2, rd_subX hf hg (lie_bracket hX1 hY1) (lie_bracket hX2 hY2),
    rd_addX hf hg (lie_bracket hX1 hY2) (lie_bracket hX2 hY1),
    ← rd_bracket hf hg hX1 hY1, ← rd_bracket hf hg hX2 hY2, ← rd_bracket hf hg hX1 hY2, ← rd_bracket hf hg hX2 hY1]
  simp only [smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  abel
end Formalism.FourierDecayAlt.P.Qx5
