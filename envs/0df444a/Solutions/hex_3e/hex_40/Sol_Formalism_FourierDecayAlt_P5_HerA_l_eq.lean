-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerA.l_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:29:41.129573+00:00
-- url     : https://prove2.me/submissions/da5d35ed-a418-42a8-b73b-6fe8d6c9579e

import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Theorems.hex_5c.hex_82.Thm_Formalism_FourierDecayAlt_P5_HerA_io_one_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {𝒜 : StarSubalgebra ℂ A}
namespace Formalism.FourierDecayAlt.P5.HerA
theorem _root_.solution (L : LevelData A r) (f : FrameData S A) (hf : IsFrame L f) {Y : ℂ} (h0 : Y ∈ f.inv)
    (h1 : Y + 1 ∈ f.inv) : f.l L Y = f.xi Y * io L.GGi * (f.F * f.TT Y 1 0 * f.Fi) := by
  rw [hf.frame_l Y h0 h1, mul_assoc _ f.F f.Fi, hf.F_Fi, mul_one]
  have e1 : (io L.GGi : SlopeTestRemainingChoices S A) * io L.GG = 1 := io_one_mul L
  have e2 := (hf.x_xi Y h0).2
  calc f.l L Y = f.xi Y * f.x Y * f.l L Y := by rw [e2, one_mul]
    _ = f.xi Y * ((io L.GGi : SlopeTestRemainingChoices S A) * io L.GG) * f.x Y * f.l L Y := by rw [e1, mul_one]
    _ = f.xi Y * io L.GGi * (io L.GG * f.x Y * f.l L Y) := by simp only [mul_assoc]
end Formalism.FourierDecayAlt.P5.HerA
