-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.rd_subX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:08:00.699451+00:00
-- url     : https://prove2.me/submissions/2cc79ce7-2680-43d8-955f-e2d59025a87a

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_25.hex_10.Thm_Formalism_FourierDecayAlt_P_Qx5_lie_sub
import Theorems.hex_af.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx5_rd_ext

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
theorem _root_.solution {f : Mx k r → E} (hf : SmoothLev k r i D f) {g X Y : Mx k r} (hg : g ∈ Glev k r i ∩ D)
    (hX : inLieLev k r i X) (hY : inLieLev k r i Y) : RdV (X - Y) f g = RdV X f g - RdV Y f g := by
  obtain ⟨U, F, hU, hgU, hF, he⟩ := hf g hg
  rw [rd_ext hU hgU hg.1 (lie_sub hX hY) hF he, rd_ext hU hgU hg.1 hX hF he, rd_ext hU hgU hg.1 hY hF he,
    Matrix.mul_sub, map_sub]
end Formalism.FourierDecayAlt.P.Qx5
