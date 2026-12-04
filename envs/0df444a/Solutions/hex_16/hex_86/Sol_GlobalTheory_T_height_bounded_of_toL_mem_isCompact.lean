-- Prove2me | solution 1 for GlobalTheory.T.height_bounded_of_toL_mem_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:30:03.934732+00:00
-- url     : https://prove2.me/submissions/fc8a1e63-0cb5-4052-ba58-d5240b3a5066

import Mathlib
import Definitions.hex_de.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompact
import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompactStatement
import Theorems.hex_c3.hex_13.Thm_GlobalTheory_HeightBound_height_le_of_isCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Q : Set (Lie E a)),
    IsCompact Q → Q ⊆ invSet E a →
    ∃ H : ℝ, ∀ y : GL (Fin a) (Cinf E), toL y.val ∈ Q → GlobalTheory.CuspRep.height y ≤ H := by
  first | exact @GlobalTheory.HeightBound.height_le_of_isCompact | exact GlobalTheory.HeightBound.height_le_of_isCompact | (intros; apply GlobalTheory.HeightBound.height_le_of_isCompact <;> assumption)
end _root_.GlobalTheory.T
