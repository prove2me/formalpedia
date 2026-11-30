-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.minor_operator_zeta_commutation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:02:35.743967+00:00
-- url     : https://prove2.me/submissions/dfd15e8f-b0b4-4c17-a418-85a55b368624

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_d9.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx5_Z2
import Theorems.hex_e7.hex_8d.Thm_Formalism_FourierDecayAlt_P_Qx5_ev_M
import Theorems.hex_3e.hex_c0.Thm_Formalism_FourierDecayAlt_P_Qx5_Eh_gl__3ec0e9
import Theorems.hex_8f.hex_58.Thm_Formalism_FourierDecayAlt_P_Qx5_vec_rel
import Theorems.hex_c3.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx5_ev_Q
import Theorems.hex_25.hex_32.Thm_Formalism_FourierDecayAlt_P_Qx5_ev_QM
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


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
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
variable (z z' : Fin (2 * r + k + 1) → ℂ)
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution (hD : IsOpen D) {t : ℕ} (a b : Fin (t + 1) → Fin (mdim k r i)) (w : ℂ) {f : Mx k r → E}
    (hf : SmoothLev k r i D f) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D) :
    Mop k r i a b w (fun y => zbF k r z z' i y • f y) g = zbF k r z z' i g • Mop k r i a b w f g -
      ∑ p : Fin (t + 1), ∑ q : Fin (t + 1), ((-1 : ℂ) ^ ((p : ℕ) + (q : ℕ)) * xbv k r z' i (a p) * yv k r z i g (b q)) •
        Mop k r i (a ∘ p.succAbove) (b ∘ q.succAbove) w f g := by
  have h := congrArg (fun X : Module.End ℂ (VS k r i D E) => (X ⟨cut k r i D f, cut_mem hD hf⟩ : Mx k r → E) g)
    (Z2 (Eh_gl hD) (vec_rel (E := E) z z' hD) t a b w)
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, Submodule.coe_sub,
    Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply] at h
  rw [ev_QM hD a b w _ hf hg, ev_M hD _ _ hg, ev_Q hD a b w hf hg] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [ev_M hD _ _ hg, ev_Q hD _ _ _ hf hg, smul_smul]
end Formalism.FourierDecayAlt.P.Qx5
