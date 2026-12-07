-- Prove2me | solution 1 for GlobalTheory.CoefPsi.realGL_vtxPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:49:44.514366+00:00
-- url     : https://prove2.me/submissions/25077642-a55a-4184-b8e8-5177597339bf

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_c9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeadingMinorsWeightVectorEqTensorExtremalVectors
import Definitions.hex_a2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiGridHighestWeightEqCompactChainParameter
import Definitions.hex_37.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFockSSelf
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_70.hex_a6.Thm_GlobalTheory_CoefModel_realGL_coe
import Theorems.hex_d0.hex_92.Thm_GlobalTheory_RowReal_compAt_vtxPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped Matrix
open GlobalTheory GlobalTheory.CoefPsi
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowReal Formalism.IndefR.Links
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.CoefPsi
theorem _root_.solution (W : G.Weil) {X : Node} (hX : PosOnb W X) (u : UG D.what₂.Tau (G.V X).rank) (τ : D.what₂.Tau) :
    (GlobalTheory.CoefModel.realGL W.θ (G.V X) (vtxPt W X u) τ : Matrix (Fin (G.V X).rank) (Fin (G.V X).rank) ℂ) =
      W.onb X τ * (u τ : Matrix (Fin (G.V X).rank) (Fin (G.V X).rank) ℂ) * (W.onb X τ)⁻¹ := by
  rw [GlobalTheory.CoefModel.realGL_coe, ← compAt_vtxPt hX u τ]
  rfl
end GlobalTheory.CoefPsi
