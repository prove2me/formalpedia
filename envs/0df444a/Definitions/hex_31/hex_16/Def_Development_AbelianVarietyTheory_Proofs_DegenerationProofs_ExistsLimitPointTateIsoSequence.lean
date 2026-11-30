-- Prove2me | Definitions.hex_31.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLimitPointTateIsoSequence
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLimitPointTateIsoSequence
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:40:40.911949+00:00
-- url     : https://prove2.me/theorems/31163258-0d91-53db-ba60-9f297282b706
-- title:
--   Exists Limit Point Tate Iso Sequence
-- statement:
--   Definitions and structural lemmas for Exists Limit Point Tate Iso Sequence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLimitPointTateIsoSequence.lean

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
namespace GlobalTheory.Ex.TateLimit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
  {k : Type} [Field k] {Q : Type} [Group Q] {act : 𝓞 E → Q → Q} {e : ℕ → Q → Q → kˣ → Prop}
end GlobalTheory.Ex.TateLimit


