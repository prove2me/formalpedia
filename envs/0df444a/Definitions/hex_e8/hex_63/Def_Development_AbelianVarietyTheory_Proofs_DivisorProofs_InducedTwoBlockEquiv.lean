-- Prove2me | Definitions.hex_e8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedTwoBlockEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedTwoBlockEquiv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:51:59.440192+00:00
-- url     : https://prove2.me/theorems/e863f210-e597-52f4-b0db-7aa98c84bdee
-- title:
--   Induced Two Block Equiv
-- statement:
--   Definitions and structural lemmas for Induced Two Block Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedTwoBlockEquiv.lean

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
namespace GlobalTheory.IndEq
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def funOf (b : Fin 2 → ℕ) (χ : Fin 2 → kˣ →* ℂˣ) :
    IndSp (pairPlace b rfl) (ofChar (pairChar k b χ)) →ₗ[ℂ] (GL (Fin (b 0 + b 1)) k → ℂ) where
  toFun f := f.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end GlobalTheory.IndEq
end


