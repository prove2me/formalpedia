-- Prove2me | Definitions.hex_c6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffMoreColumns
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffMoreColumns
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T21:01:42.691129+00:00
-- url     : https://prove2.me/theorems/c632e83e-5d9c-5720-80fd-f974738ec597
-- title:
--   Coeff More Columns
-- statement:
--   Definitions and structural lemmas for Coeff More Columns, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CoeffMoreColumns.lean

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_59.hex_50.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalvesFreeAndAdjoint
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FormTies
open scoped Classical
namespace GlobalTheory.MoreColumns
open GlobalTheory.DatumInverseCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
end GlobalTheory.MoreColumns


