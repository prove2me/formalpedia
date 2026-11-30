-- Prove2me | Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:38:29.866832+00:00
-- url     : https://prove2.me/theorems/3b6c05bd-c9a1-570f-8f18-dbe62bc168bc
-- title:
--   Cell Bru
-- statement:
--   Definitions and structural lemmas for Cell Bru, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellBru.lean

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_23.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Matrix
section Bru
variable {K : Type} [Field K] {n : ℕ}
def bruL (u : Fin n → K) (p : Fin n) : Matrix (Fin n) (Fin n) K :=
  fun a k => (if a = k then 1 else 0) + u a * (if k = p then 1 else 0)
def bruU (w : Fin n → K) (q : Fin n) : Matrix (Fin n) (Fin n) K :=
  fun k c => (if k = c then 1 else 0) + (if k = q then 1 else 0) * w c
def bruRed (m : ℕ) (M : Matrix (Fin n) (Fin n) K) (σ : Fin n → Fin n) : Prop :=
  (∀ b b' : Fin n, b.val < m → b'.val < m → σ b = σ b' → b = b') ∧
  (∀ b : Fin n, b.val < m → M (σ b) b ≠ 0) ∧
  (∀ b : Fin n, b.val < m → ∀ a, a ≠ σ b → M a b = 0) ∧
  (∀ b : Fin n, b.val < m → ∀ c, c ≠ b → M (σ b) c = 0)
end Bru
end Formalism.MainNotions.BridgeLemma
end


