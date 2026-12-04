-- Prove2me | solution 1 for PositivityTheory.RL.exp_preserves
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:28:57.889456+00:00
-- url     : https://prove2.me/submissions/5651005d-b14b-449a-bc6d-e469e0f3a0cf

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution {Y J : Matrix ι ι ℂ} (h : Yᴴ * J + J * Y = 0) :
    (NormedSpace.exp Y)ᴴ * J * NormedSpace.exp Y = J := by
  letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  letI : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hs : SemiconjBy J (-Y) Yᴴ := by
    unfold SemiconjBy
    rw [Matrix.mul_neg]
    exact (eq_neg_of_add_eq_zero_left h).symm
  have h2 := hs.exp_right
  unfold SemiconjBy at h2
  have h3 : NormedSpace.exp (-Y) * NormedSpace.exp Y = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl Y).neg_left, neg_add_cancel, NormedSpace.exp_zero]
  rw [← Matrix.exp_conjTranspose]
  erw [← h2]
  erw [mul_assoc, h3, mul_one]
