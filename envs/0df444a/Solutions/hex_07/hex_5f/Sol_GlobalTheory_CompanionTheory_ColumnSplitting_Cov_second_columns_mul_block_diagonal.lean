-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ColumnSplitting.Cov.second_columns_mul_block_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T05:00:39.334484+00:00
-- url     : https://prove2.me/submissions/1726109c-9ac6-4c3a-8d1d-bb81154221e3

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_54.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientLeviEquivariance
import Definitions.hex_99.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralShiftHerm
import Definitions.hex_a4.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondColumnsMulBlockDiagonal
import Theorems.hex_ed.hex_98.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_Cov_jn_bl
import Theorems.hex_68.hex_47.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_Cov_jn_c
import Theorems.hex_b5.hex_94.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_Cov_second_columns_join_eq
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting GlobalTheory.CompanionTheory.ColumnSplitting.Cov
variable {D : D7} {n t : ℕ} {B W : HSp D}
namespace GlobalTheory.CompanionTheory.ColumnSplitting.Cov
theorem _root_.solution (hn : W.rank + t = n) {a : ℕ} (U : Mx D a n) (g : Mx D t t) :
    c2 hn (mm U (bl hn 1 0 0 g)) = mm (c2 hn U) g := by
  conv_lhs => rw [← jn_c hn U, jn_bl, second_columns_join_eq]
end GlobalTheory.CompanionTheory.ColumnSplitting.Cov
