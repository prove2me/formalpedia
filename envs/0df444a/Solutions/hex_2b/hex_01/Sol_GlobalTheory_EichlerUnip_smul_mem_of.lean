-- Prove2me | solution 1 for GlobalTheory.EichlerUnip.smul_mem_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:01:29.193361+00:00
-- url     : https://prove2.me/submissions/74ba23c1-06d5-41f5-be2a-08acf361d577

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.EichlerUnip
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
namespace GlobalTheory.EichlerUnip
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {c : E} (hc : ∃ o : 𝓞 E, (o : E) = c) {x : S.V}
    (hx : x ∈ Λ) : c • x ∈ Λ := by
  obtain ⟨o, rfl⟩ := hc
  have h := Λ.smul_mem o hx
  rw [← algebraMap_smul E o x] at h
  exact h
end GlobalTheory.EichlerUnip
