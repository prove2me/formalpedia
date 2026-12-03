-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerA.frameAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:07:51.591829+00:00
-- url     : https://prove2.me/submissions/0e069f54-e951-458c-871b-120f17ee5935

import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Theorems.hex_6c.hex_29.Thm_Formalism_FourierDecayAlt_P5_HerA_d_mem
import Theorems.hex_53.hex_75.Thm_Formalism_FourierDecayAlt_P5_HerA_cl_ofWord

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
theorem _root_.solution (L : LevelData A r) (st : Start A) (hL : IsStarLevel L) (hst : IsLevelStart L st)
    (hg : Gens 𝒜 L st) (w : List (Letter ℂ S)) (hA : admitted st w) (e e' : Ix S) :
    (ofWord L st w).F e e' ∈ 𝒜 ∧ (ofWord L st w).d L e e' ∈ 𝒜 := by
  have hC := cl_ofWord L st hL hst hg w hA
  exact ⟨hC.1 e e', d_mem L st _ hC hg.1 e e'⟩
end Formalism.FourierDecayAlt.P5.HerA
