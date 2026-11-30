-- Prove2me | solution 1 for GlobalTheory.Dict.Stab.cop_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:40:52.969055+00:00
-- url     : https://prove2.me/submissions/d720df17-a01b-4ef7-8993-562e0847ad96

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_8b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralDetSubOne
import Definitions.hex_e9.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetFrameNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Stab
open Matrix NumberField GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
namespace GlobalTheory.Dict.Stab
theorem _root_.solution {O : Type} [CommRing O] {𝔞 𝔟 : Ideal O} {s : O} (h : 𝔞 ≤ 𝔟)
    (hs : IsCoprime (Ideal.span {s}) 𝔞) : IsCoprime (Ideal.span {s}) 𝔟 := by
  obtain ⟨a, m, hm, e⟩ := cop_iff.1 hs
  exact cop_iff.2 ⟨a, m, h hm, e⟩
end GlobalTheory.Dict.Stab
