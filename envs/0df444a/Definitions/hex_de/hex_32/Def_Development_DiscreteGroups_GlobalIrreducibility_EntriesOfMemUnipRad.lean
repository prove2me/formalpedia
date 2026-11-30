-- Prove2me | Definitions.hex_de.hex_32.Def_Development_DiscreteGroups_GlobalIrreducibility_EntriesOfMemUnipRad
-- name    : Development_DiscreteGroups_GlobalIrreducibility_EntriesOfMemUnipRad
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:45:05.086782+00:00
-- url     : https://prove2.me/theorems/de32f385-556f-527c-b2e4-0a2ac1728966
-- title:
--   Entries Of Mem Unip Rad
-- statement:
--   Definitions and structural lemmas for Entries Of Mem Unip Rad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/EntriesOfMemUnipRad.lean

import Definitions.hex_48.hex_47.Def_Development_DiscreteGroups_GlobalIrreducibility_GoodColUInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
namespace DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}
def TopLeft (j : ℕ) (x : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ i l : Fin n, (j ≤ i.val ∨ j ≤ l.val) → x i l = (1 : Matrix (Fin n) (Fin n) k) i l
def dotj (j : ℕ) (ξ c : Fin n → k) : k := ∑ i : Fin n, if i.val < j then ξ i * c i else 0
def rowMul (j : ℕ) (ξ : Fin n → k) (Y : Matrix (Fin n) (Fin n) k) : Fin n → k :=
  fun a => ∑ i : Fin n, if i.val < j then ξ i * Y i a else 0
def colMul (j : ℕ) (Y : Matrix (Fin n) (Fin n) k) (c : Fin n → k) : Fin n → k :=
  fun i => ∑ a : Fin n, if a.val < j then Y i a * c a else 0
end DiscreteGroups.sglob.LConvGenM


