-- Prove2me | Definitions.hex_5d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapComp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapComp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T23:01:26.190725+00:00
-- url     : https://prove2.me/theorems/5db45039-1d90-564e-83c9-bd20010a3b72
-- title:
--   Obj Map Comp
-- statement:
--   Definitions and structural lemmas for Obj Map Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ObjMapComp.lean

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtLevZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
namespace GlobalTheory.UPel.HT.EtLev
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.UPel.HT.EtLev


