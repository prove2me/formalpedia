-- Prove2me | Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwFin
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwFin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:28:26.817698+00:00
-- url     : https://prove2.me/theorems/b9d1ea11-8e78-5a72-8942-990cbebc632d
-- title:
--   Tw Fin
-- statement:
--   Definitions and structural lemmas for Tw Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwFin.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.TwFin
def TwFin {H : Type} [Group H] (θ : H →* H) (K : Subgroup H) (δ N : H) : Prop :=
  ∀ E : Finset H, ∃ D : Finset H, ∀ t : H, t * N = N * t → (∃ e ∈ E, ∃ k ∈ K, t⁻¹ * δ * θ t = e * k) →
    ∃ u ∈ GlobalTheory.BCT.twCent θ δ, ∃ d ∈ D, ∃ k ∈ K, t = u * d * k
end GlobalTheory.TwFin


