-- Prove2me | solution 1 for BookProof.SmHamiltonian.realCoeff_smCovD
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:19:14.374953+00:00
-- url     : https://prove2.me/submissions/d64f4cae-10d7-48c5-b8de-ef8d1cf48cfe

-- Generated from ChapterSmHamiltonian.lean — solution of BookProof.SmHamiltonian.realCoeff_smCovD
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Theorems.hex_4f.hex_82.Thm_BookProof_YangMillsHermite_RealCoeff_add
import Theorems.hex_fc.hex_74.Thm_BookProof_YangMillsHermite_RealCoeff_mul
import Theorems.hex_15.hex_4f.Thm_BookProof_YangMillsHermite_RealCoeff_smul
import Theorems.hex_1a.hex_9f.Thm_BookProof_YangMillsHermite_RealCoeff_sum
import Theorems.hex_5b.hex_18.Thm_BookProof_YangMillsHermite_realCoeff_X
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.SmHamiltonian




open MvPolynomial
open BookProof.SmOneParticle
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension

noncomputable section

variable {D : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (P : SmParams) (co : Fin 163 → Fin D) (a : Fin 4) (i : Fin 3) :
    RealCoeff (smCovD P co a i) := by

  refine RealCoeff.add (RealCoeff.add (realCoeff_X _) (RealCoeff.smul ?_)) (RealCoeff.smul ?_)
  · exact RealCoeff.sum fun j _ => RealCoeff.sum fun b _ =>
      RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _))
  · exact RealCoeff.sum fun b _ => RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _))
