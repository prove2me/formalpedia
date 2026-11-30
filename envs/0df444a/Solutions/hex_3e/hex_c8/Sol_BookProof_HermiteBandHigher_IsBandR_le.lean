-- Prove2me | solution 1 for BookProof.HermiteBandHigher.IsBandR.le
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T14:47:56.380261+00:00
-- url     : https://prove2.me/submissions/2617c202-22d4-4eec-b08e-458cdfb7bf18

-- Generated from ChapterHermiteBandCalculusHigher.lean — solution of BookProof.HermiteBandHigher.IsBandR.le
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Theorems.hex_45.hex_35.Thm_BookProof_HermiteBandHigher_gpow_mono
import Theorems.hex_eb.hex_e1.Thm_BookProof_HermiteBandHigher_Band_monoG
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
open BookProof.HermiteBandHigher




noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteBand

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {r m m' : ℕ} {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ}
    (hm : m ≤ m') (h : IsBandR r m T) : IsBandR r m' T := by

  obtain ⟨M, C, hC, hB⟩ := h
  exact ⟨M, C, hC, Band.monoG hC (fun n => gpow_mono hm n) hB⟩
