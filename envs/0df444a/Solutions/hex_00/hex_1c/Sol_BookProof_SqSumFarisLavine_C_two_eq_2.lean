-- Prove2me | solution 2 for BookProof.SqSumFarisLavine.C_two_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:14:23.079478+00:00
-- url     : https://prove2.me/submissions/ac2a2969-12dc-4bda-ba09-7cee49619075

-- Generated from ChapterSqSumFarisLavine.lean — theorem BookProof.SqSumFarisLavine.C_two_eq
import Mathlib
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
open BookProof.SqSumFarisLavine












open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.FarisLavine
open BookProof.GaussCoreQuadBounds

noncomputable section

variable {D : ℕ} {R : Type*} [Fintype R]
theorem solution : (C (2 : ℂ) : MvPolynomial (Fin D) ℂ) = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
