-- Prove2me | solution 1 for BookProof.HermiteBandHigher.IsBandDeg.add
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T14:48:30.162988+00:00
-- url     : https://prove2.me/submissions/8b08e9da-5ebf-4ec2-bda9-c7f12d0b00c2

-- Generated from ChapterHermiteBandCalculusHigher.lean — solution of BookProof.HermiteBandHigher.IsBandDeg.add
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Theorems.hex_2f.hex_b3.Thm_BookProof_HermiteBandHigher_Band_monoR
import Theorems.hex_3c.hex_7b.Thm_BookProof_HermiteBandHigher_IsBandR_monoR
import Theorems.hex_55.hex_7b.Thm_BookProof_HermiteBandHigher_IsBandR_add
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
open BookProof.HermiteBandHigher




noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.SirkFinitePrecision
open BookProof.SirkFinitePrecision.CertInterval

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {m : ℕ} {T S : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ}
    (hT : IsBandDeg m T) (hS : IsBandDeg m S) : IsBandDeg m (T + S) := by

  obtain ⟨r₁, h₁⟩ := hT
  obtain ⟨r₂, h₂⟩ := hS
  exact ⟨max r₁ r₂, (h₁.monoR (le_max_left _ _)).add (h₂.monoR (le_max_right _ _))⟩
