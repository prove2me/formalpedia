-- Prove2me | solution 1 for BookProof.SmHamiltonian.realCoeff_smMagB
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T15:02:47.775693+00:00
-- url     : https://prove2.me/submissions/e12e4afd-02fe-44f6-ac90-088a78126ef2

-- Generated from ChapterSmHamiltonian.lean — solution of BookProof.SmHamiltonian.realCoeff_smMagB
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Theorems.hex_ff.hex_64.Thm_BookProof_SmHamiltonian_RealCoeff_sub_prime
import Theorems.hex_15.hex_4f.Thm_BookProof_YangMillsHermite_RealCoeff_smul
import Theorems.hex_1a.hex_9f.Thm_BookProof_YangMillsHermite_RealCoeff_sum
import Theorems.hex_5b.hex_18.Thm_BookProof_YangMillsHermite_realCoeff_X
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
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
theorem solution (co : Fin 163 → Fin D) (i : Fin 3) : RealCoeff (smMagB co i) :=
  RealCoeff.smul (RealCoeff.sum fun _ _ => RealCoeff.sum fun _ _ =>
      RealCoeff.smul (RealCoeff.sub_prime (realCoeff_X _) (realCoeff_X _)))
