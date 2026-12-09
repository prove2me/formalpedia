-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThTw.quad_shift_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:42:32.462963+00:00
-- url     : https://prove2.me/submissions/67bc7cb7-e0cd-40de-97a5-d96a2103101c

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_f4.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCovariance
import Definitions.hex_0f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantWeylInvolution
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Definitions.hex_10.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixInjective
import Definitions.hex_ac.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTwistIdentity
import Theorems.hex_8e.hex_57.Thm_GlobalTheory_CompanionTheory_ThTw_pr_add_left
import Theorems.hex_d2.hex_fe.Thm_GlobalTheory_CompanionTheory_ThTw_pr_add_right
import Theorems.hex_79.hex_d1.Thm_GlobalTheory_CompanionTheory_ThTw_trace_mul_pr
import Theorems.hex_b6.hex_b1.Thm_GlobalTheory_CompanionTheory_ThTw_trace_swap_pr
import Theorems.hex_92.hex_31.Thm_P2M_GlobalTheory_CompanionTheory_ThTw_halfTr_add___fcdeff1e084c
import Theorems.hex_f9.hex_0c.Thm_GlobalTheory_CompanionTheory_EisCovar_Unip_halfTr_add_cA
import Theorems.hex_25.hex_08.Thm_GlobalTheory_CompanionTheory_HermPoisson_halfTr_add_cA
import Theorems.hex_37.hex_7c.Thm_GlobalTheory_OpTrace_trace_add
import Theorems.hex_de.hex_74.Thm_GlobalTheory_SW_FourierJ_pr_add_left
import Theorems.hex_78.hex_42.Thm_GlobalTheory_SW_Vac_pr_add_left
import Theorems.hex_9a.hex_2c.Thm_GlobalTheory_SW_Vac_pr_add_right
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
theorem _root_.solution (b₀ : HermE D ρ) {b : Mx D p p} (hb : adj b = b) (u v : Mx D ρ p) :
    halfTr (Matrix.trace (b ⬝ pr b₀ (u + v) (u + v))) =
      halfTr (Matrix.trace (b ⬝ pr b₀ u u)) + trA (Matrix.trace (pr b₀ u (v ⬝ b))) +
        halfTr (Matrix.trace (pr b₀ v (v ⬝ b))) := by
  rw [pr_add_left, pr_add_right, pr_add_right, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add, halfTr_add'', halfTr_add'', halfTr_add'', trace_swap_pr b₀ hb u v,
    trace_mul_pr, trace_mul_pr, ← Unip.halfTr_add_cA (Matrix.trace (b ⬝ pr b₀ u v))]
  abel
end GlobalTheory.CompanionTheory.ThTw
