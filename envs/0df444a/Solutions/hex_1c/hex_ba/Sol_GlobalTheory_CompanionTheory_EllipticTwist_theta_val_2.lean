-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.EllipticTwist.theta_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:20.754477+00:00
-- url     : https://prove2.me/submissions/d7a0d236-7c99-49f7-a122-b45e14d41d22

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_cb.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEigenbasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EllipticTwist
variable {n : ℕ}
theorem solution (g : GL (Fin n) ℂ) :
    (thetaR (starRingEnd ℂ) n g).val = (g⁻¹).valᴴ := by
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
  | (try unfold thetaR; try unfold starRingEnd; try unfold val; first | rfl | simp_all | ring | omega | grind | aesop)
