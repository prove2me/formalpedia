-- Prove2me | solution 1 for GlobalTheory.KZ.MeroRoot.rootHs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:30:16.362564+00:00
-- url     : https://prove2.me/submissions/09411bab-c164-4332-9d4f-c6a2a5219572

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_b8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceOverJLineOfUpperHalfPlanePointStatement
import Definitions.hex_57.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AnMeromorphicAtUpperHalfPlaneStatement
import Definitions.hex_18.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHolomorphicRootUpperHalfPlaneOfOrderDvdStatement
import Definitions.hex_65.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUn
import Theorems.hex_3d.hex_86.Thm_GlobalTheory_T_exists_holomorphic_root_upperHalfPlane_of_order_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open Filter Topology
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.MeroRoot
namespace GlobalTheory.KZ.MeroRoot
theorem _root_.solution (h : ℂ → ℂ) (m : ℕ) (hm : 0 < m) (hh : DifferentiableOn ℂ h Hs)
    (hdiv : ∀ τ ∈ Hs, ∀ k : ℤ, meromorphicOrderAt h τ = (k : WithTop ℤ) → (m : ℤ) ∣ k) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Hs ∧ ∀ z ∈ Hs, g z ^ m = h z := GlobalTheory.T.exists_holomorphic_root_upperHalfPlane_of_order_dvd h m hm hh hdiv
end GlobalTheory.KZ.MeroRoot
