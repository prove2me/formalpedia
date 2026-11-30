-- Prove2me | Definitions.hex_e4.hex_bf.Def_Development_DiscreteGroups_GlobalIrreducibility_TopLeftElemInv
-- name    : Development_DiscreteGroups_GlobalIrreducibility_TopLeftElemInv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:43:49.457586+00:00
-- url     : https://prove2.me/theorems/e4bf87ed-4549-53a4-b864-46f320b7edf2
-- title:
--   Top Left Elem Inv
-- statement:
--   Definitions and structural lemmas for Top Left Elem Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/TopLeftElemInv.lean

import Definitions.hex_9f.hex_87.Def_Development_DiscreteGroups_GlobalIrreducibility_TopLeftXAInv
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
variable (j : ℕ) (hj : j < n) (hj1 : 1 ≤ j) {p : Fin n} (hp : p.val < j) (hne : p ≠ i0 j hj hj1)
include hp
end DiscreteGroups.sglob.LConvGenM


