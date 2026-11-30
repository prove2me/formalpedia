-- Prove2me | solution 1 for BookProof.QgMultiHalfDensity.multiHalfDensityUnitary_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T16:55:35.563104+00:00
-- url     : https://prove2.me/submissions/83f5744a-0669-4c4b-9bd3-ee7a343fa28a

-- Generated from ChapterQgMultiHalfDensity.lean — solution of BookProof.QgMultiHalfDensity.multiHalfDensityUnitary_symm_apply
import Mathlib
import Definitions.hex_41.hex_7b.Def_ChapterQgMultiHalfDensity
import Theorems.hex_ad.hex_6e.Thm_BookProof_QgMultiHalfDensity_mpUnitary_symm_apply
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_75.hex_7a.Def_ChapterQuantumGravityHalfDensity
import Definitions.hex_7a.hex_00.Def_ChapterScalaronDensitizedTransfer
open BookProof.QgMultiHalfDensity




open MeasureTheory Set
open BookProof.NavierStokesFlow.FockContinuum
open BookProof.QuantumGravityHalfDensity

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {mu : Measure X} {nu : Measure Y} {Phi : X → Y} {Psi : Y → X}
variable {g : Y → ℝ}
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)
variable [SFinite mu]

set_option maxHeartbeats 1000000 in
theorem solution (h : Lp ℂ 2 (qgSrcMeasure.prod mu)) :
    ((multiHalfDensityUnitary mu).symm h : ℝ × X → ℂ)
      =ᵐ[BookProof.ScalaronDensitized.physMeasure.prod mu]
        fun p => (h : ℝ × X → ℂ) (Real.sqrt p.1, p.2) := mpUnitary_symm_apply _ _ _ h
