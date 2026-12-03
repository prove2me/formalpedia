-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerA.permutation_left_entries_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:15.80805+00:00
-- url     : https://prove2.me/submissions/4dc593ea-3d40-4df5-948c-5fd3cd2b2887

import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Theorems.hex_91.hex_1a.Thm_Formalism_FourierDecayAlt_P5_HerA_eU_mem
import Theorems.hex_5a.hex_72.Thm_Formalism_FourierDecayAlt_P5_eU_mem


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
theorem _root_.solution (a : S) : E2 𝒜 (Q0 a : M2 (SlopeTestRemainingChoices S A)) := by
  intro i j
  exact eU_mem a i j
end Formalism.FourierDecayAlt.P5.HerA
