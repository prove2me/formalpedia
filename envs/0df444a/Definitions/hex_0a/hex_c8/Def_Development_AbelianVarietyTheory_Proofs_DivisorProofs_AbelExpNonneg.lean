-- Prove2me | Definitions.hex_0a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelExpNonneg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelExpNonneg
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:23:44.134379+00:00
-- url     : https://prove2.me/theorems/0ac8df3a-f7d9-4ba5-9cd3-eb873e0fc188
-- title:
--   Abel Exp Nonneg
-- statement:
--   Definitions and structural lemmas for Abel Exp Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelExpNonneg.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.FlagZ
def abelExp {ι : Type} {N : ℕ} (lam : ι → Fin N → ℤ) (x : ι × Fin (N + 1)) : ℤ :=
  if h : 0 < (x.2 : ℕ) ∧ (x.2 : ℕ) < N then
    lam x.1 ⟨(x.2 : ℕ) - 1, by omega⟩ - lam x.1 ⟨x.2, h.2⟩
  else 0
end GlobalTheory.FlagZ


