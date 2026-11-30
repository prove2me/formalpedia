-- Prove2me | Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:06:35.254757+00:00
-- url     : https://prove2.me/theorems/517ba1d4-1d61-422f-b0ac-325c0d95a5c6
-- title:
--   Universally Closed Of Is Closed Range
-- statement:
--   Definitions and structural lemmas for Universally Closed Of Is Closed Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOfIsClosedRange.lean

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.ProperLimit
def GoodAt {Y P : Scheme.{0}} (q : Y ⟶ P) (y : Y) : Prop :=
  ∃ W : P.Opens, q y ∈ W ∧ UniversallyClosed (q ∣_ W)
def HasCover {X S : Scheme.{0}} (p : X ⟶ S) (V : Set X) : Prop :=
  ∃ (Y P : Scheme.{0}) (π : Y ⟶ X) (q : Y ⟶ P) (t : P ⟶ S), UniversallyClosed π ∧ Surjective π ∧ IsProper t ∧
    π ≫ p = q ≫ t ∧ ∀ y, π y ∈ V → GoodAt q y
end GlobalTheory.ProperLimit


