-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LatticeToWeightTransfer.function_slope_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:02:45.023538+00:00
-- url     : https://prove2.me/submissions/40ca3c2b-8cbc-4d5d-8606-11ba7a549487

import Definitions.hex_2f.hex_04.Def_Formalism_SizeWindowBrackets_SlopeHypothesesRounded
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_60.hex_fb.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LevelOfCongruence
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_2e.hex_29.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SlopeInequalityOfLattices
import Theorems.hex_5a.hex_38.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_lattice_numerics
import Theorems.hex_e9.hex_9b.Thm_Formalism_LFunctionChainParameters_MatrixLatticeEstimates_joint_a_ramified_holds
import Theorems.hex_d1.hex_d8.Thm_Formalism_LFunctionChainParameters_MatrixLatticeEstimates_transfer_conclusion_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
open Formalism.CorankShareLayerCake.FR Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LatticeToWeightTransfer
open Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds
variable {U0 : Type} [Fintype U0] {W : U0 → Type} [∀ u0, Fintype (W u0)]
  [∀ u0, Nonempty (W u0)] {Top : Type} [Fintype Top] {m f : ℕ}
variable (D : Data U0 W Top m f) (C : Consts)
namespace Formalism.LFunctionChainParameters.LatticeToWeightTransfer
theorem _root_.solution : BridgeFS D := by
  intro u0 K Wd κ κ₁ _ _ _ _ _ _ _ _ _ _ _ _ V ι _ _ _ _ _ _ b' X' cc b X N B v Y Y' Ball γ ιf _ _
    Bf Vr Dstar sg η0 η1 e0 de hyp hSide
  obtain ⟨hId, hG, hγ, hBV, hV, hD, hsg, hsg20, hR, h0, h0', h1, he0, hse, hde, hde4, hcor, hS, hη,
    he⟩ := hyp
  have hN := lattice_numerics D u0 b' X' cc b X N B v Y Y' Ball hId hG hSide
  have h := MatrixLatticeEstimates.joint_a_ramified_holds K Wd κ κ₁ (W u0) V ι b' X' cc b X N B (D.h u0) v Y Y' Ball γ ιf Bf
    Vr (D.s u0) (D.uF u0) (D.HH u0) (D.del u0) Dstar sg η0 η1 e0 de hG hN hγ hBV hV hD hsg hsg20 hR
    h0 h0' h1 he0 hse hde hde4 hcor hS
  unfold ConclFAt
  rw [hId.2.2.2.1, hη, he]
  exact (MatrixLatticeEstimates.transfer_conclusion_holds _ _ _ _ _ _ _ _).1 h
end Formalism.LFunctionChainParameters.LatticeToWeightTransfer
