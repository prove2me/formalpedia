-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerD.measurableSet_glueMapI_DomR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:05:25.260187+00:00
-- url     : https://prove2.me/submissions/1db15408-dcb9-4759-884e-4d8262a34b46

import Definitions.hex_0b.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualCptOfOuter
import Definitions.hex_12.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCfLast
import Definitions.hex_16.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableOfContinuousOnZero
import Definitions.hex_c6.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianSquareIntegrableAll
import Theorems.hex_81.hex_d6.Thm_Formalism_FourierDecayAlt_P5_HerD_glueMapI_continuous
import Theorems.hex_f0.hex_5b.Thm_Formalism_FourierDecayAlt_P5_DomR_eq
import Theorems.hex_b7.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx5_Glev_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P5.HerD
theorem _root_.solution (i : Fin (r + 1)) (c : Fin r → ℂ) :
    MeasurableSet (glueMapI (k := k) i c ⁻¹' DomR k r z z') := by
  rw [DomR_eq, Set.preimage_inter]
  exact ((Formalism.FourierDecayAlt.P.Qx5.isOpen_OpR k r z z').preimage (glueMapI_continuous i c)).measurableSet.inter
    (((Formalism.FourierDecayAlt.P.Qx5.Glev_closed (Fin.last r)).preimage continuous_snd).preimage
      (glueMapI_continuous i c)).measurableSet
end Formalism.FourierDecayAlt.P5.HerD
