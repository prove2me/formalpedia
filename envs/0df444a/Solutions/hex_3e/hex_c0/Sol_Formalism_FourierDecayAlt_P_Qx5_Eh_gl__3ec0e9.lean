-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.Eh_gl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:17:15.545374+00:00
-- url     : https://prove2.me/submissions/b9a43635-0409-4dc4-8e08-29ce2928bc0d

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_dc.hex_44.Thm_Formalism_FourierDecayAlt_P_Qx5_eh_gl
import Theorems.hex_81.hex_62.Thm_Formalism_FourierDecayAlt_P_Qx5_end_ext
import Theorems.hex_db.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx5_ev_E
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_5f.hex_36.Thm_Formalism_FourierDecayAlt_P_Qx2_good_eh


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
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution (hD : IsOpen D) : GlRel (Eh (E := E) (i := i) hD) := by
  intro a b c d
  refine end_ext fun v g hg => ?_
  have h := eh_gl v.2.1 hg a b c d
  have e1 : (Eh hD a b (Eh hD c d v) : Mx k r → E) g =
      EH k r (posL k r i a) (posL k r i b) (EH k r (posL k r i c) (posL k r i d) (v : Mx k r → E)) g := by
    rw [ev_E hD a b _ hg]
    exact (good_eh hD a b).loc _ _ (fun x hx => ev_E hD c d v hx) g hg
  have e2 : (Eh hD c d (Eh hD a b v) : Mx k r → E) g =
      EH k r (posL k r i c) (posL k r i d) (EH k r (posL k r i a) (posL k r i b) (v : Mx k r → E)) g := by
    rw [ev_E hD c d _ hg]
    exact (good_eh hD c d).loc _ _ (fun x hx => ev_E hD a b v hx) g hg
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, Submodule.coe_sub, Pi.sub_apply, e1, e2, h,
    LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply]
  congr 1
  · split_ifs
    · exact (ev_E hD a d v hg).symm
    · rfl
  · split_ifs
    · exact (ev_E hD c b v hg).symm
    · rfl
end Formalism.FourierDecayAlt.P.Qx5
