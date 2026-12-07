-- Prove2me | solution 2 for BookProof.NavierStokesFlow.FockOfFock.add_single_sub_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:44:01.171826+00:00
-- url     : https://prove2.me/submissions/02ae48e5-8c56-4c03-9a30-4a0571c553ee

-- Generated from ChapterNavierStokesFockSpace.lean — theorem BookProof.NavierStokesFlow.FockOfFock.add_single_sub_single
import Mathlib
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockOfFock








open FullEsa



variable {ι : Type*}














variable {ι : Type*}











variable {M : Type*} [DecidableEq M]
theorem solution (m : M) (n : Conf M) :
    (n + Finsupp.single m 1 : Conf M) - Finsupp.single m 1 = n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
