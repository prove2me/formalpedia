-- Prove2me | solution 1 for BookProof.MixedLinearEsa.potMomOp_essentiallySelfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T22:03:19.754906+00:00
-- url     : https://prove2.me/submissions/6e357461-384f-459d-9ce2-3b577fbd8fc4

-- Generated from ChapterMixedLinearEsa.lean — solution of BookProof.MixedLinearEsa.potMomOp_essentiallySelfAdjoint
import Mathlib
import Definitions.hex_66.hex_3b.Def_ChapterMixedLinearEsa
import Theorems.hex_47.hex_d0.Thm_BookProof_MixedLinearEsa_potMomOp_deficiencyTrivialAt
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
open BookProof.MixedLinearEsa




open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace LineDeriv
open BookProof.StrichartzWave BookProof.FourierMultiplierEsa BookProof.FarisLavine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 1000000 in
theorem solution {W θ : V → ℝ} (hW : Function.HasTemperateGrowth W)
    {m : V} (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ)
    (hθd : ∀ x, HasDerivAt (fun t : ℝ => θ (x + t • m)) (-(W x)) 0) :
    EssentiallySelfAdjointOn (schwartzDomain V) (opL2 (potMomOp W m)) :=
  ⟨potMomOp_deficiencyTrivialAt hW hθ hθd (by simp),
      potMomOp_deficiencyTrivialAt hW hθ hθd (by simp)⟩
