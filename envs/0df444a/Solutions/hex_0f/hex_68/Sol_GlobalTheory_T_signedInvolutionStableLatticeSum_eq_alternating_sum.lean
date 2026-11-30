-- Prove2me | solution 1 for GlobalTheory.T.signedInvolutionStableLatticeSum_eq_alternating_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:00:50.033241+00:00
-- url     : https://prove2.me/submissions/865cbb5f-203b-4998-8262-9fe7d2a1be77

import Mathlib
import Definitions.hex_b2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SignedInvolutionStableLatticeSumEqAlternatingSum
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_67.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SignedInvolutionStableLatticeSumEqAlternatingSumStatement
import Theorems.hex_14.hex_b1.Thm_GlobalTheory_UnitLemma_Desc_HH_eq_alternating_GG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc Polynomial Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : UQ) (B : InvAlg K) (ι : Type) [Fintype ι] [DecidableEq ι] (e π : ι → B.A) (S : Finset ι), B.LieReg → IsFrame B e π S → ∀ I ⊆ S, ∀ u : B.A, IsUnit u → HH B π I (S \ I) u 1 = ∑ J ∈ S.powerset, (-1 : ℚ) ^ (J ∩ I).card * B.GG ((∏ j ∈ J, π j) * u) := by
  first | exact @GlobalTheory.UnitLemma.Desc.HH_eq_alternating_GG | exact GlobalTheory.UnitLemma.Desc.HH_eq_alternating_GG | (intros; apply GlobalTheory.UnitLemma.Desc.HH_eq_alternating_GG <;> assumption)
end _root_.GlobalTheory.T
