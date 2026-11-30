-- Prove2me | solution 1 for GlobalTheory.EichlerUnip.eich_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:46:35.390981+00:00
-- url     : https://prove2.me/submissions/ae4da4b3-f6a4-46ab-aac3-0ee38d3758b0

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Theorems.hex_1a.hex_56.Thm_GlobalTheory_EichlerUnip_integral_of_unimodular
import Theorems.hex_2b.hex_01.Thm_GlobalTheory_EichlerUnip_smul_mem_of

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
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} (hΛ : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) {σ w : S.V} {t : E}
    (hσ : σ ∈ Λ) (hw : w ∈ Λ) (ht : ∃ o : 𝓞 E, (o : E) = t) {x : S.V} (hx : x ∈ Λ) :
    eich S σ w t x ∈ Λ := by
  rw [eich_apply]
  obtain ⟨a, ha⟩ := integral_of_unimodular S hΛ hσ hx
  obtain ⟨b, hb⟩ := integral_of_unimodular S hΛ hw hx
  obtain ⟨o, ho⟩ := ht
  have hob : ∃ c : 𝓞 E, (c : E) = t * S.hT w x := ⟨o * b, by rw [← ho, ← hb]; rfl⟩
  exact Λ.sub_mem (Λ.add_mem (Λ.sub_mem hx (smul_mem_of S ⟨a, ha⟩ hw)) (smul_mem_of S ⟨b, hb⟩ hσ))
    (smul_mem_of S hob hw)
end GlobalTheory.EichlerUnip
