-- Prove2me | Definitions.hex_c5.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankInverseBounds
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankInverseBounds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:52:13.09545+00:00
-- url     : https://prove2.me/theorems/c5d7a932-1be9-4394-b515-7f6303c9e23b
-- title:
--   Rank Inverse Bounds
-- statement:
--   Definitions and structural lemmas for Rank Inverse Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/RankInverseBounds.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln34.RankInverseBounds
open Module
open scoped Classical
variable {O V : Type*} [CommRing O] [IsDomain O] [AddCommGroup V] [Module O V]
def Inv (γ : V →ₗ[O] V) (K' P : Submodule O V) : Submodule O V :=
  P ⊓ K'.comap (γ - LinearMap.id)
abbrev InvQ (γ : V →ₗ[O] V) (K' P : Submodule O V) : Type _ :=
  ↥(Inv γ K' P) ⧸ K'.comap (Inv γ K' P).subtype
abbrev Gr (P P' : Submodule O V) : Type _ := ↥P ⧸ P'.comap P.subtype
end Formalism.MainNotions.N.Ln34.RankInverseBounds
end


