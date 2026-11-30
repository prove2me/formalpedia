-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.sm_inner_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:26:27.591496+00:00
-- url     : https://prove2.me/submissions/753ae18a-0fe7-49ff-80c4-afcd4851529c

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_7a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGQLFam
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_d8.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedF
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_df.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellInversePair
import Definitions.hex_b3.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCSecMove
import Theorems.hex_fa.hex_20.Thm_Formalism_FourierDecayAlt_P_PBI_hsInner_comp_left
import Theorems.hex_a5.hex_d5.Thm_Formalism_FourierDecayAlt_P_PBI_hsInner_comp_right
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution {k r : ℕ} (Bs : B.RealPlaceData k r Wp Wq) {h h' : B.Mat k r} (hh : h ∈ UWset k r Bs.z)
    (hh' : h' ∈ UWset k r Bs.z') (A C : Wq →L[ℂ] Wp) :
    inner ℂ (B.hsVec ((Bs.π h).comp (A.comp (Bs.π' h')))) (B.hsVec ((Bs.π h).comp (C.comp (Bs.π' h')))) =
      inner ℂ (B.hsVec A) (B.hsVec C) := by
  have h1 := Formalism.FourierDecayAlt.P.PBI.hsInner_comp_left (Bs.π h) (Bs.π_unitary h hh) (C.comp (Bs.π' h')) (A.comp (Bs.π' h'))
  have h2 := Formalism.FourierDecayAlt.P.PBI.hsInner_comp_right (Bs.π' h') (Bs.π'_unitary h' hh') C A
  unfold B.hsInner at h1 h2
  rw [h1, h2]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
