-- Prove2me | solution 1 for GlobalTheory.T.krull_dim_generization_drop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:40:59.542567+00:00
-- url     : https://prove2.me/submissions/60764a56-d7c8-4b6a-8122-70cf973779a3

import Mathlib
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KrullDimGenerizationDrop
import Mathlib
import Definitions.hex_3f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KrullDimGenerizationDropStatement
import Theorems.hex_39.hex_2a.Thm_GlobalTheory_ringKrullDim_stalk_nonpos_of_specializes_of_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (q η : X), η ⤳ q → η ≠ q → ringKrullDim (X.presheaf.stalk q) ≤ 1 → ringKrullDim (X.presheaf.stalk η) ≤ 0 := by
  first | exact @GlobalTheory.ringKrullDim_stalk_nonpos_of_specializes_of_ne | exact GlobalTheory.ringKrullDim_stalk_nonpos_of_specializes_of_ne | (intros; apply GlobalTheory.ringKrullDim_stalk_nonpos_of_specializes_of_ne <;> assumption)
end _root_.GlobalTheory.T
