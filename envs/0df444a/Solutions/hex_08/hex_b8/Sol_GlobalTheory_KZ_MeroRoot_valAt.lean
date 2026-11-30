-- Prove2me | solution 1 for GlobalTheory.KZ.MeroRoot.valAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:39:04.318738+00:00
-- url     : https://prove2.me/submissions/b4181db6-4845-4609-b481-e6b64337d1d3

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_b8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceOverJLineOfUpperHalfPlanePointStatement
import Definitions.hex_57.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AnMeromorphicAtUpperHalfPlaneStatement
import Definitions.hex_18.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHolomorphicRootUpperHalfPlaneOfOrderDvdStatement
import Definitions.hex_65.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUn
import Theorems.hex_62.hex_fc.Thm_GlobalTheory_T_exists_place_over_jLine_of_upperHalfPlane_point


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
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (τ : ℂ) (hτ : τ ∈ Hs) :
    ∃ W : ValuationSubring X.K, X.OverY W ∧ ∀ x : X.K, W.valuation x = 1 → ∀ φ : ℂ → ℂ,
      X.an x = (φ : Mero) → meromorphicOrderAt φ τ = 0 := GlobalTheory.T.exists_place_over_jLine_of_upperHalfPlane_point X τ hτ
end GlobalTheory.KZ.MeroRoot
