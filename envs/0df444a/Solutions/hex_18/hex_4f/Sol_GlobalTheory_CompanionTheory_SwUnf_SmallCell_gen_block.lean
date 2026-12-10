-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwUnf.SmallCell.gen_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T11:18:09.453286+00:00
-- url     : https://prove2.me/submissions/3f6150ab-73f5-44fe-8f9b-ba252638cd8c

import Mathlib
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_62.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCell
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummableCell
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCellsDecomposition
import Definitions.hex_f3.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinRationalPoints
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Definitions.hex_a6.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorization
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS GlobalTheory.Eis GlobalTheory.CompanionTheory.SwUnf
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwUnf GlobalTheory.CompanionTheory.SwUnf.SmallCell
open GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.LeftInvSect
variable {R : Type} [CommRing R] {n : ℕ}
namespace GlobalTheory.CompanionTheory.SwUnf.SmallCell
theorem _root_.solution (A C As Cs : Matrix (Fin n) (Fin n) R) (Vc : Matrix (Fin n) (Fin 1) R)
    (Rw : Matrix (Fin 1) (Fin n) R) (Rs : Matrix (Fin n) (Fin 1) R) (Vs : Matrix (Fin 1) (Fin n) R) (τ : R)
    (hC : C ⬝ Vc = 0) (hCs : Vs ⬝ Cs = 0) (hcomm : Cs * A = As * C) :
    C * (τ • (Vc ⬝ Rw + Rs ⬝ Vs)) * Cs = 0 ∧ (1 - A * (τ • (Vc ⬝ Rw + Rs ⬝ Vs)) * Cs).det = 1 := by
  have hνC : (τ • (Vc ⬝ Rw + Rs ⬝ Vs)) * Cs = τ • (Vc ⬝ (Rw ⬝ Cs)) := by
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hCs, Matrix.mul_zero, add_zero]
  constructor
  · rw [Matrix.mul_assoc, hνC, Matrix.mul_smul, ← Matrix.mul_assoc, hC, Matrix.zero_mul, smul_zero]
  · have ha : 1 - A * (τ • (Vc ⬝ Rw + Rs ⬝ Vs)) * Cs = 1 - (τ • (A ⬝ Vc)) ⬝ (Rw ⬝ Cs) := by
      rw [Matrix.mul_assoc A, hνC, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    have hYX : (Rw ⬝ Cs) ⬝ (τ • (A ⬝ Vc)) = 0 := by
      rw [Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc Cs, hcomm, Matrix.mul_assoc As, hC,
        Matrix.mul_zero, Matrix.mul_zero, smul_zero]
    rw [ha, Matrix.det_one_sub_mul_comm, hYX, sub_zero, Matrix.det_one]
end GlobalTheory.CompanionTheory.SwUnf.SmallCell
