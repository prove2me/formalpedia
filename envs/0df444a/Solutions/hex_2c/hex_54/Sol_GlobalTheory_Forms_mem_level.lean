-- Prove2me | solution 1 for GlobalTheory.Forms.mem_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:06:10.549168+00:00
-- url     : https://prove2.me/submissions/65408c8d-4a92-44b3-ab41-b263eabf7675

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {Y Y' : Type*} [AddCommGroup Y] [AddCommGroup Y']
namespace GlobalTheory.Forms
theorem _root_.solution {M : ℤ} {L : Submodule ℤ (Bil Y ℤ)} {b : Bil Y ℤ} :
    b ∈ level M L ↔ ∃ c ∈ L, M • c = b := Iff.rfl
end GlobalTheory.Forms
