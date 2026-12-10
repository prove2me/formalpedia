-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SigL.cv_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:08:24.322479+00:00
-- url     : https://prove2.me/submissions/c5e1ae9c-6f3c-4179-a948-bde203b32c21

import Mathlib
import Definitions.hex_de.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetBox
import Definitions.hex_27.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIdeleAbsDetUnitaryAdelicEqOne
import Definitions.hex_dc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddHaarCharLeftRightMatrixMulAdeleTensor
import Definitions.hex_5b.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRight
import Theorems.hex_85.hex_13.Thm_GlobalTheory_CompanionTheory_SigL_rh_sum_right
import Theorems.hex_6b.hex_80.Thm_GlobalTheory_CompanionTheory_SigL_rh_add_zero
import Theorems.hex_50.hex_aa.Thm_GlobalTheory_CompanionTheory_SigL_mat_right_apply
import Theorems.hex_12.hex_7f.Thm_GlobalTheory_CompanionTheory_SigL_cv_of_idem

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
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SigL
variable {D : D7} {a b c r t : ℕ}
namespace GlobalTheory.CompanionTheory.SigL
theorem _root_.solution {S : Finset (Pl D)} {e : AE D} (hS : IsIdem S e) {v : Pl D} (hv : v ∉ S) {M : Mx D b b}
    (hM : e • (M - 1) = M - 1) (x : Mx D a b) (i : Fin a) (j : Fin b) : cv D v ((mm x M) i j) = cv D v (x i j) := by
  have e1 : (mm x M) i j = x i j + ∑ k, x i k * (M - 1) k j := mat_right_apply M x i j
  rw [e1]
  exact rh_add_zero _ _ _ (rh_sum_right _ _ _ _ fun k => cv_of_idem hS hv hM k j)
end GlobalTheory.CompanionTheory.SigL
