-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerA.zfn_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:47:28.238051+00:00
-- url     : https://prove2.me/submissions/51093905-d6b0-4f67-84b2-52cf1c31c1ed

import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Theorems.hex_92.hex_0a.Thm_Formalism_FourierDecayAlt_P5_HerA_io_mem
import Theorems.hex_e6.hex_12.Thm_Formalism_FourierDecayAlt_P5_io_mem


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
theorem _root_.solution (L : LevelData A r) (hz : ∀ g ∈ zfns L, g ∈ 𝒜) :
    (io L.ζ : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 ∧ (io L.ζi : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 ∧ (io L.ζb : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 ∧
      (io L.ζbi : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 ∧ (io L.GG : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 ∧ (io L.GGi : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 := by
  exact ⟨io_mem (hz _ (by simp [zfns])), io_mem (hz _ (by simp [zfns])), io_mem (hz _ (by simp [zfns])), io_mem (hz _ (by simp [zfns])), io_mem (hz _ (by simp [zfns])), io_mem (hz _ (by simp [zfns]))⟩
end Formalism.FourierDecayAlt.P5.HerA
