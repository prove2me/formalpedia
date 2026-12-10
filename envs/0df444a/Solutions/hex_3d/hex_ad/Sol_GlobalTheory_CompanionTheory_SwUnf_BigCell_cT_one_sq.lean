-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwUnf.BigCell.cT_one_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T11:48:29.898784+00:00
-- url     : https://prove2.me/submissions/07fa2615-f9fc-4c20-a45b-069bcc3dfe77

import Mathlib
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_62.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCell
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummableCell
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCellsDecomposition
import Definitions.hex_f3.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinRationalPoints
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Definitions.hex_74.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellCosetsHermitianParam
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold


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
open PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.LeftInvSect GlobalTheory.CompanionTheory.Hypotheses₂.WeilU
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwUnf GlobalTheory.CompanionTheory.SwUnf.BigCell
variable {K : Type} [Field K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.SwUnf.BigCell
theorem _root_.solution (σ : K →+* K) : cT σ (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  unfold cT
  rw [Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]
end GlobalTheory.CompanionTheory.SwUnf.BigCell
