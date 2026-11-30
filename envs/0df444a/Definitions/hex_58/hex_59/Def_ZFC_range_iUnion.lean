-- Prove2me | Definitions.hex_58.hex_59.Def_ZFC_range_iUnion
-- name    : ZFC_range_iUnion
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:37:28.012393+00:00
-- url     : https://prove2.me/theorems/585952ed-c9b7-5fff-b4e3-d9281cb56fa3
-- title:
--   Range of a family of sets and the indexed union `⋃ i, f i`
-- statement:
--   Indexed families: for a family $f : \alpha \to \mathsf{ZFC}$ on a small indexing type, the **range** `range f` and the **indexed union** $\bigcup_i f\,i$ (defined as the union of the range), with the scoped `⋃` notation.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean

import Mathlib.Logic.Small.Basic
import Definitions.hex_67.hex_81.Def_ZFC_core
import Definitions.hex_d1.hex_c7.Def_ZFC_ops

/-!
# Range of a family of sets and the indexed union `⋃ i, f i`

Transplanted verbatim from `Mathlib/SetTheory/ZFC/Basic.lean`
(mathlib4, commit 2dc7c52a612156bc7b283c0c429483a9529a5d29), with every declaration placed in the mission
namespace `ZFC` (Mathlib's own `ZFSet` namespace is deliberately not imported
by mission files).
-/

universe u

namespace ZFC

section Small

variable {α : Type*} [Small.{u} α]

/-- The range of a type-indexed family of sets. -/
noncomputable def range (f : α → ZFC.{u}) : ZFC.{u} :=
  ⟦⟨_, Quotient.out ∘ f ∘ (equivShrink α).symm⟩⟧

/-- Indexed union of a family of ZFC sets. Uses `⋃` notation, scoped under the `ZFC` namespace. -/
noncomputable def iUnion (f : α → ZFC.{u}) : ZFC.{u} :=
  sUnion (range f)

@[inherit_doc iUnion] scoped notation3 "⋃ " (...)", " r:60:(scoped f => iUnion f) => r

end Small

end ZFC


