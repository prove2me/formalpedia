-- Prove2me | solution 1 for GlobalTheory.Dict.TieModel.image_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:36:38.022436+00:00
-- url     : https://prove2.me/submissions/e7928914-b955-4c25-9df1-655d89a3d42b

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
variable {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
omit [IsCMField E]
namespace GlobalTheory.Dict.TieModel
theorem _root_.solution {α : Type} (hn : r ≤ n) (x : Fin n → α) :
    x '' {b | b.val < r} = Set.range fun i => x (Fin.castLE hn i) := by
  ext a
  exact ⟨fun ⟨b, hb, e⟩ => ⟨⟨b, hb⟩, e⟩, fun ⟨i, e⟩ => ⟨_, i.2, e⟩⟩
end GlobalTheory.Dict.TieModel
