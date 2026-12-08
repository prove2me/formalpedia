-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.WaveSpd.UnitaryCurve.continuous_exp_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:40:54.814774+00:00
-- url     : https://prove2.me/submissions/31759a0e-f25e-4fa9-b5f5-26a95aa10dc0

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_ae.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SkewHermitianUnitaryFlow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.UnitaryCurve
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem solution {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (fun t : ℝ => NormedSpace.exp (t • Y)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold NormedSpace.exp; first | fun_prop | continuity | measurability | simp_all | aesop)
