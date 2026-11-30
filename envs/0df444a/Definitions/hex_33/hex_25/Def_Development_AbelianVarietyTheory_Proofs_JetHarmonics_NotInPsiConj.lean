-- Prove2me | Definitions.hex_33.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotInPsiConj
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotInPsiConj
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:15:30.451269+00:00
-- url     : https://prove2.me/theorems/332598db-6b6a-5385-a704-2cb8d73968b3
-- title:
--   Not In Psi Conj
-- statement:
--   Definitions and structural lemmas for Not In Psi Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NotInPsiConj.lean

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace GlobalTheory.LabSelf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.LabSelf


