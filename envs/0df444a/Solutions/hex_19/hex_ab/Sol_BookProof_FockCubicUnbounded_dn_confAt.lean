-- Prove2me | solution 1 for BookProof.FockCubicUnbounded.dn_confAt
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-21T11:51:52.494993+00:00
-- url     : https://prove2.me/submissions/40a21c9e-4604-4fe6-8e4c-9cda21916e9e

-- Generated from ChapterFockCubicUnbounded.lean — solution of BookProof.FockCubicUnbounded.dn_confAt
import Mathlib
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Theorems.hex_73.hex_3b.Thm_BookProof_FockSecondQuantization_dn_of_ne
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockCubicUnbounded



noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation
open BookProof.FockSecondQuantization

set_option maxHeartbeats 1000000 in
theorem solution (k m : ℕ) : dn k (confAt k m) = confAt k (m - 1) := by

  refine Finsupp.ext fun i => ?_
  rcases eq_or_ne i k with rfl | h
  · simp [dn, confAt]
  · rw [dn_of_ne _ h]
    simp [confAt, h]
