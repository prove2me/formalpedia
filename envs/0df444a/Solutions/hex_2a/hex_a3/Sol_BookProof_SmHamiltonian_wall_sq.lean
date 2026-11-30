-- Prove2me | solution 1 for BookProof.SmHamiltonian.wall_sq
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-10-13T10:31:14.007986+00:00
-- url     : https://prove2.me/submissions/274b2720-898c-4eda-82fe-23eed691d762

-- Generated from ChapterSmHamiltonian.lean — theorem BookProof.SmHamiltonian.wall_sq
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
open BookProof.SmHamiltonian



open MvPolynomial
open BookProof.SmOneParticle
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension

noncomputable section

variable {D : ℕ}
open BookProof.SmHamiltonian

theorem solution(P : SmParams) (q : ℝ) :
    1 / 2 * (Real.sqrt (P.lam / 2) * (q - P.vev ^ 2)) ^ 2
      = P.lam / 4 * (q - P.vev ^ 2) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by linarith [P.lam_nonneg])]
  ring
