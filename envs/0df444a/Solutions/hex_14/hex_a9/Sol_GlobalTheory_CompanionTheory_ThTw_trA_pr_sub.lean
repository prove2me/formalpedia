-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThTw.trA_pr_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T20:38:41.522078+00:00
-- url     : https://prove2.me/submissions/468e39da-7a4a-4158-821e-e3c0a5455331

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_f4.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCovariance
import Definitions.hex_0f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantWeylInvolution
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Definitions.hex_10.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixInjective
import Definitions.hex_ac.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTwistIdentity
import Theorems.hex_8e.hex_57.Thm_GlobalTheory_CompanionTheory_ThTw_pr_add_left
import Theorems.hex_05.hex_13.Thm_GlobalTheory_CompanionTheory_ThTw_pr_neg_left
import Theorems.hex_b9.hex_ff.Thm_GlobalTheory_CompanionTheory_ThTw_trA_pr_comm
import Theorems.hex_25.hex_4d.Thm_GlobalTheory_CompanionTheory_EisCovar_Weyl_trA_add
import Theorems.hex_ba.hex_d3.Thm_GlobalTheory_CompanionTheory_EisCovar_Weyl_trA_neg
import Theorems.hex_37.hex_7c.Thm_GlobalTheory_OpTrace_trace_add
import Theorems.hex_de.hex_74.Thm_GlobalTheory_SW_FourierJ_pr_add_left
import Theorems.hex_78.hex_42.Thm_GlobalTheory_SW_Vac_pr_add_left
import Theorems.hex_06.hex_c8.Thm_GlobalTheory_SW_Vac_pr_neg_left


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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.EisCovar PositivityTheory.GramSchwartzFunctions.EC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTw
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}
namespace GlobalTheory.CompanionTheory.ThTw
theorem _root_.solution (b₀ : HermE D ρ) (x w X : Mx D ρ p) :
    trA (Matrix.trace (pr b₀ (x - w) X)) = trA (Matrix.trace (pr b₀ x X)) - trA (Matrix.trace (pr b₀ X w)) := by
  rw [sub_eq_add_neg, pr_add_left, pr_neg_left, Matrix.trace_add, Matrix.trace_neg, Weyl.trA_add, Weyl.trA_neg,
    sub_eq_add_neg, trA_pr_comm b₀ X w]
end GlobalTheory.CompanionTheory.ThTw
