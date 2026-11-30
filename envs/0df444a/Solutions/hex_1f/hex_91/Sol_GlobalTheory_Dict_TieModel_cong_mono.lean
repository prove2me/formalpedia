-- Prove2me | solution 1 for GlobalTheory.Dict.TieModel.cong_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:12:56.088333+00:00
-- url     : https://prove2.me/submissions/5f46b96d-1b68-408e-866c-04cceef9bbc3

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_CoeffCongFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open GlobalTheory.SW.Lev
open Formalism.L2.Pj
open scoped Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.TieModel
noncomputable section
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {r n : ℕ} {X : Data E r}
namespace GlobalTheory.Dict.TieModel
theorem _root_.solution {𝔞 𝔟 : Ideal (𝓞 E)} (h : 𝔞 ≤ 𝔟) {u v : Fin r → E} (H : Cong X 𝔞 u v) : Cong X 𝔟 u v := by
  obtain ⟨s, hs, H⟩ := H
  obtain ⟨a, m, hm, e⟩ := cop_iff.1 hs
  exact ⟨s, cop_iff.2 ⟨a, m, h hm, e⟩, Submodule.smul_mono h le_rfl H⟩
end GlobalTheory.Dict.TieModel
