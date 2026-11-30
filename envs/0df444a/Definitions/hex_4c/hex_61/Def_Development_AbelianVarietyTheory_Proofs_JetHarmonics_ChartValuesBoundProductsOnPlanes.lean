-- Prove2me | Definitions.hex_4c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartValuesBoundProductsOnPlanes
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartValuesBoundProductsOnPlanes
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:30:09.176052+00:00
-- url     : https://prove2.me/theorems/4c610998-55fa-50f9-b85c-20191aff91d2
-- title:
--   Chart Values Bound Products On Planes
-- statement:
--   Definitions and structural lemmas for Chart Values Bound Products On Planes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ChartValuesBoundProductsOnPlanes.lean

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_77.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValEqSelfStatement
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
namespace GlobalTheory.RowAt
end GlobalTheory.RowAt


