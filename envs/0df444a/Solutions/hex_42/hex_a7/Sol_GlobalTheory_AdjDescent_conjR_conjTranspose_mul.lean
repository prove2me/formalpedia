-- Prove2me | solution 1 for GlobalTheory.AdjDescent.conjR_conjTranspose_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:39:30.459601+00:00
-- url     : https://prove2.me/submissions/267bb94c-644e-4dc8-ba3e-7874f8c30031

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_1c.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointIntertwinerDiscreteSeriesDescends
import Theorems.hex_24.hex_c0.Thm_GlobalTheory_AdjDescent_jm_mul_jm
import Theorems.hex_b9.hex_ff.Thm_GlobalTheory_AdjDescent_jm_conjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
open Matrix
open GlobalTheory GlobalTheory.AdjDescent
namespace GlobalTheory.AdjDescent
theorem _root_.solution {p q : ℕ} (Z : Mat p q) : (conjR Z)ᴴ * Jm p q = -(Jm p q * Z) := by
  unfold conjR adjZ
  rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, jm_conjTranspose, Matrix.neg_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, jm_mul_jm, Matrix.mul_one]
end GlobalTheory.AdjDescent
