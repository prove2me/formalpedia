-- Prove2me | Definitions.hex_bc.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IsKRelationCompactWordAction
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IsKRelationCompactWordAction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T14:33:04.201267+00:00
-- url     : https://prove2.me/theorems/bc32e813-b595-5d88-934a-f7843b67ceb1
-- title:
--   Is KRelation Compact Word Action
-- statement:
--   Definitions and structural lemmas for Is KRelation Compact Word Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/IsKRelationCompactWordAction.lean

import Definitions.hex_ec.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SACommSES
import Definitions.hex_ec.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestKTypeVectorExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]
  {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M}
def sC (V : Submodule ℂ M) (a b : Fin n) : Module.End ℂ (KS (n := n) V) :=
  Finsupp.lsum ℂ fun p => if p.2 = b then Finsupp.lsingle (p.1, a) else 0
def compactWordAction (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (V : Submodule ℂ M)
    (hV : IsKStableSub ε E V) (a b : Fin n) : Module.End ℂ (KS (n := n) V) :=
  sA ε E V hV a b - sC V a b
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone


