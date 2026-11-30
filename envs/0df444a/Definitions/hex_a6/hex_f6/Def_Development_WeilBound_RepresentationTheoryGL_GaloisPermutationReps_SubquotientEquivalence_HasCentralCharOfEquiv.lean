-- Prove2me | Definitions.hex_a6.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_HasCentralCharOfEquiv
-- name    : Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_HasCentralCharOfEquiv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T06:12:31.747352+00:00
-- url     : https://prove2.me/theorems/a6f614fe-92ba-58fb-913c-e9e949a75f6f
-- title:
--   Has Central Char Of Equiv
-- statement:
--   Definitions and structural lemmas for Has Central Char Of Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/HasCentralCharOfEquiv.lean

import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.DzCount
namespace CentralCharacterTransfer
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end CentralCharacterTransfer
end PositivityTheory.Rg.DzCount
end


