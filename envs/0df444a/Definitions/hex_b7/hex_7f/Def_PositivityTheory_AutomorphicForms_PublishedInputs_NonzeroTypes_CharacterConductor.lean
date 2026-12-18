-- Prove2me | Definitions.hex_b7.hex_7f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CharacterConductor
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CharacterConductor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T10:06:25.963844+00:00
-- url     : https://prove2.me/theorems/b77ff5f2-220d-5adb-aac7-7cacc5f234b7
-- title:
--   Character Conductor
-- statement:
--   Definitions and structural lemmas for Character Conductor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/CharacterConductor.lean

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
namespace UpperTheory.TNZ
namespace Grp
namespace CharacterConductor
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def CS (ψ : 𝒪[k]ˣ →* ℂˣ) : Set ℕ :=
  {c | ∀ u : 𝒪[k]ˣ, (u : 𝒪[k]) - 1 ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ c → ψ u = 1}
end CharacterConductor
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Grp
end UpperTheory.TNZ


