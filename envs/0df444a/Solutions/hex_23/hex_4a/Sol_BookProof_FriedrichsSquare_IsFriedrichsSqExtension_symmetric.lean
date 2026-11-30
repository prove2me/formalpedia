-- Prove2me | solution 1 for BookProof.FriedrichsSquare.IsFriedrichsSqExtension.symmetric
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T01:10:35.439996+00:00
-- url     : https://prove2.me/submissions/30f22f54-8a9b-4bda-a20f-5f73b3cc3585

-- Generated from ChapterFriedrichsSquareFactorization.lean — solution of BookProof.FriedrichsSquare.IsFriedrichsSqExtension.symmetric
import Mathlib
import Definitions.hex_a3.hex_04.Def_ChapterFriedrichsSquareFactorization
import Theorems.hex_5d.hex_ea.Thm_BookProof_QgOuterFockFL_Comparison_selfAdjoint
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_3c.hex_8f.Def_ChapterClosureUniqueness
import Definitions.hex_15.hex_b3.Def_ChapterStoneConverse
open BookProof.FriedrichsSquare




open BookProof.FarisLavine BookProof.EsaClosure BookProof.ClosureUniqueness
open BookProof.ClosureUniqueness
open BookProof.ChapterStoneMeasurable
open BookProof.ChapterStoneMeasurable.WeakMeasurableUnitaryGroup

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D : Submodule ℂ F}

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D : Submodule ℂ F}
variable [CompleteSpace F]

set_option maxHeartbeats 1000000 in
theorem solution {A : D →ₗ[ℂ] F} {hstab : ∀ v : D, (A v : F) ∈ D}
    {R : Submodule ℂ (F × F)} (h : IsFriedrichsSqExtension A hstab R) :
    ∀ p ∈ R, ∀ q ∈ R, (inner ℂ p.2 q.1 : ℂ) = inner ℂ p.1 q.2 := by

  intro p hp q hq
  have hq' : q ∈ adjPairs R := by rw [h.selfAdjoint]; exact hq
  exact hq' p hp
