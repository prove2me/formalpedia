-- Prove2me | Definitions.hex_54.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesLthPowerOfPderivVanishModMaximal
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesLthPowerOfPderivVanishModMaximal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:12:33.396725+00:00
-- url     : https://prove2.me/theorems/549f2141-e91c-56d9-a5c4-89e378ae50ae
-- title:
--   Mv Power Series Lth Power Of Pderiv Vanish Mod Maximal
-- statement:
--   Definitions and structural lemmas for Mv Power Series Lth Power Of Pderiv Vanish Mod Maximal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesLthPowerOfPderivVanishModMaximal.lean

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_c6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EqZeroOfGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace GlobalTheory.SeriesFrobRoot
variable {C : Type} [Field C] {V : VF C} {σ : Type}
open TeichPair
end GlobalTheory.SeriesFrobRoot


