-- Prove2me | Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T17:29:02.741663+00:00
-- url     : https://prove2.me/theorems/b341f6c0-fe23-4342-ae31-b4ea57946a26
-- title:
--   Map Mul Vec Mem Of Mem Span
-- statement:
--   Definitions and structural lemmas for Map Mul Vec Mem Of Mem Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapMulVecMemOfMemSpan.lean

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N
namespace GlobalTheory.SplitField
def EndSpanned {Γ L : Type} [Group Γ] [Field L] {a : ℕ} (τ : Γ →* GL (Fin a) L)
    (W : Submodule L (Fin a → L)) : Prop :=
  ∀ φ : W →ₗ[L] W, ∃ X ∈ Submodule.span L (Set.range fun g => ((τ g : GL (Fin a) L) : Matrix (Fin a) (Fin a) L)),
    ∀ w : W, X.mulVec (w : Fin a → L) = (φ w : Fin a → L)
end GlobalTheory.SplitField
namespace GlobalTheory.SplitField
end GlobalTheory.SplitField
namespace GlobalTheory.SplitField
end GlobalTheory.SplitField


