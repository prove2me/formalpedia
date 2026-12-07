-- Prove2me | solution 2 for BookProof.FriedrichsSquare.mem_flipGraph_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:47:40.357303+00:00
-- url     : https://prove2.me/submissions/f45b1d99-21bc-432c-8def-c915738cf0fe

-- Generated from ChapterFriedrichsSquareFactorization.lean — theorem BookProof.FriedrichsSquare.mem_flipGraph_iff
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_3c.hex_8f.Def_ChapterClosureUniqueness
import Mathlib
import Definitions.hex_a3.hex_04.Def_ChapterFriedrichsSquareFactorization
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
open BookProof.EsaClosure
open BookProof.FriedrichsSquare



open BookProof.FarisLavine BookProof.EsaClosure BookProof.ClosureUniqueness

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D : Submodule ℂ F}

variable [CompleteSpace F]
theorem solution {A : D →ₗ[ℂ] F} {p : WithLp 2 (F × F)} :
    p ∈ flipGraph A ↔ ((WithLp.ofLp p).2, -(WithLp.ofLp p).1) ∈ clGraph A := by 
  exact Iff.rfl
