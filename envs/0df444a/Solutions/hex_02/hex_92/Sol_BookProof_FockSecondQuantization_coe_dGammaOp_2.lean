-- Prove2me | solution 2 for BookProof.FockSecondQuantization.coe_dGammaOp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:05:17.020002+00:00
-- url     : https://prove2.me/submissions/406dcd46-f9d5-43c5-87a9-3cbfa14009c3

-- Generated from ChapterFockSecondQuantization.lean — theorem BookProof.FockSecondQuantization.coe_dGammaOp
import Mathlib
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization







open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.FriedrichsExtension
open BookProof.HashimotoShiftInvert

noncomputable section
theorem solution (col : ℕ → (ℕ →₀ ℂ)) (x : lpFiniteModes Conf) :
    dGammaOp col x = toLp (dGamma col (fockEquiv.symm x)) := by 
  rfl
