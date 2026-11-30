-- Prove2me | solution 1 for GlobalTheory.T.exists_holomorphic_root_upperHalfPlane_of_order_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:22:29.770802+00:00
-- url     : https://prove2.me/submissions/89a65225-673b-45f4-ba51-c87ccd87d70d

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHolomorphicRootUpperHalfPlaneOfOrderDvd
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_18.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHolomorphicRootUpperHalfPlaneOfOrderDvdStatement
import Theorems.hex_91.hex_08.Thm_GlobalTheory_RootHs_rootHs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.KZ
open Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (h : ℂ → ℂ) (m : ℕ), 0 < m → DifferentiableOn ℂ h Hs → (∀ τ ∈ Hs, ∀ k : ℤ, meromorphicOrderAt h τ = (k : WithTop ℤ) → (m : ℤ) ∣ k) → ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Hs ∧ ∀ z ∈ Hs, g z ^ m = h z := by
  first | exact @GlobalTheory.RootHs.rootHs | exact GlobalTheory.RootHs.rootHs | (intros; apply GlobalTheory.RootHs.rootHs <;> assumption)
end _root_.GlobalTheory.T
