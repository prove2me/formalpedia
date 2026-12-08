-- Prove2me | solution 3 for BookProof.FockSecondQuantization.coe_dGammaOp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:09:41.263784+00:00
-- url     : https://prove2.me/submissions/276601bd-e2f9-4c77-b4f1-a4d665a8e33c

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold dGammaOp; try unfold col; try unfold toLp; first | rfl | simp_all | ring | omega | grind | aesop)
