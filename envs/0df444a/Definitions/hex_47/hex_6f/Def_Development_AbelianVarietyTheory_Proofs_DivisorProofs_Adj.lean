-- Prove2me | Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:55.003391+00:00
-- url     : https://prove2.me/theorems/476f6cad-3ee9-5349-85d4-b7366f6bba16
-- title:
--   Adj
-- statement:
--   Definitions and structural lemmas for Adj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Adj.lean

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_d4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
namespace GlobalTheory.Vert.Model.FlagPair
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : GlobalTheory.Vert.Model O}
  {E E' : Z.X.Modules} {φ : Z.GenIso E E'} {N : ℕ}
def Adj (P P' : GlobalTheory.Vert.Model.FlagPair φ N) : Prop :=
  ∃ j : Fin (N + 1), ∀ i, i ≠ j → P.fl.SameStep P'.fl i ∧ P.fl'.SameStep P'.fl' i
end GlobalTheory.Vert.Model.FlagPair


