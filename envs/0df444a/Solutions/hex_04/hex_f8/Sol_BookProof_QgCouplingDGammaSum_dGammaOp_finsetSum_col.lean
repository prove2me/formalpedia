-- Prove2me | solution 1 for BookProof.QgCouplingDGammaSum.dGammaOp_finsetSum_col
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T08:21:57.072799+00:00
-- url     : https://prove2.me/submissions/6601d242-099e-4cff-a2ff-cf48163a7f7e

-- Generated from ChapterQgCouplingDGammaSum.lean — solution of BookProof.QgCouplingDGammaSum.dGammaOp_finsetSum_col
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Theorems.hex_b2.hex_01.Thm_BookProof_QgCouplingDGammaSum_dGamma_finsetSum_col
import Theorems.hex_02.hex_92.Thm_BookProof_FockSecondQuantization_coe_dGammaOp
import Theorems.hex_4b.hex_ea.Thm_BookProof_FockSecondQuantization_toLpL_apply
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
open BookProof.QgCouplingDGammaSum




open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

variable {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem solution (s : Finset ι) (cols : ι → ℕ → (ℕ →₀ ℂ))
    (x : lpFiniteModes Conf) :
    dGammaOp (fun k => ∑ i ∈ s, cols i k) x = ∑ i ∈ s, dGammaOp (cols i) x := by

  rw [coe_dGammaOp, dGamma_finsetSum_col]
  rw [show (∑ i ∈ s, dGamma (cols i) (fockEquiv.symm x)) =
      ∑ i ∈ s, dGamma (cols i) (fockEquiv.symm x) from rfl]
  rw [← toLpL_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [toLpL_apply, coe_dGammaOp]
