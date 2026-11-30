-- Prove2me | solution 1 for BookProof.HermiteBandHigher.isBandDeg_mulOp_multiset
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T14:58:42.59998+00:00
-- url     : https://prove2.me/submissions/c9805823-e2f5-49bd-ba5b-cd640ed6d910

-- Generated from ChapterHermiteBandCalculusHigher.lean — solution of BookProof.HermiteBandHigher.isBandDeg_mulOp_multiset
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Theorems.hex_a8.hex_e5.Thm_BookProof_HermiteBandHigher_IsBandR_comp
import Theorems.hex_b4.hex_87.Thm_BookProof_HermiteBandHigher_IsBandDeg_comp
import Theorems.hex_29.hex_cb.Thm_BookProof_HermiteBandHigher_isBandDeg1_mulXPoly
import Theorems.hex_a2.hex_fd.Thm_BookProof_HermiteBandHigher_isBandDeg_one_op
import Theorems.hex_b1.hex_70.Thm_BookProof_HermiteBandHigher_mulOp_eq_mulXPoly
import Theorems.hex_60.hex_59.Thm_BookProof_HermiteBandHigher_mulOp_one
import Theorems.hex_97.hex_97.Thm_BookProof_HermiteBandHigher_mulOp_mul
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
open BookProof.HermiteBandHigher




noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.ChapterF7

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (s : Multiset (Fin d)) :
    IsBandDeg (Multiset.card s)
      (mulOp ((s.map (fun i => (X i : MvPolynomial (Fin d) ℂ))).prod)) := by

  classical
  induction s using Multiset.induction_on with
  | empty => simpa [mulOp_one] using (isBandDeg_one_op (d := d))
  | cons i s ih =>
      have hprod : ((i ::ₘ s).map (fun j => (X j : MvPolynomial (Fin d) ℂ))).prod
          = (X i : MvPolynomial (Fin d) ℂ)
              * (s.map (fun j => (X j : MvPolynomial (Fin d) ℂ))).prod := by
        simp
      rw [hprod, mulOp_mul, Multiset.card_cons]
      have := (isBandDeg1_mulXPoly (d := d) i).comp ih
      rw [mulOp_eq_mulXPoly]
      simpa [Nat.add_comm] using this
