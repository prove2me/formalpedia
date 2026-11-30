-- Prove2me | Definitions.hex_96.hex_56.Def_Development_WeilBound_CoreStatements_FlagImmersions_NormDetEq
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_NormDetEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:06:36.818105+00:00
-- url     : https://prove2.me/theorems/96567527-1832-59f3-b7c8-cf34c89fb479
-- title:
--   Norm Det Eq
-- statement:
--   Definitions and structural lemmas for Norm Det Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/NormDetEq.lean

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace RootFieldNumerics
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
namespace MS
def headEquiv {N k : ℕ} (h : k ≤ N) : Fin k ≃ {a : Fin N // (a : ℕ) < k} where
  toFun i := ⟨Fin.castLE h i, i.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
section
variable {p q : ℕ} {Γ : Matrix (Fin p) (Fin p) ℂ} {C : Matrix (Fin q) (Fin q) ℂ} {M : Matrix (Fin p) (Fin (p + q)) ℂ}
  {P : Matrix (Fin q) (Fin (p + q)) ℂ} {S : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
end
end MS
open MS
end RootFieldNumerics


