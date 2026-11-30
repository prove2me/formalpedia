-- Prove2me | Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
-- name    : Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T10:41:51.549394+00:00
-- url     : https://prove2.me/theorems/caa35de2-97de-5be9-a92e-584e39d16239
-- title:
--   Col OKOf Path
-- statement:
--   Definitions and structural lemmas for Col OKOf Path, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColOKOfPath.lean

import Definitions.hex_2d.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.LemmaBAlt
section Strip
end Strip
section Col
variable {N r K : ℕ}
structure ColOK (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) : Prop where
  rise : ∀ (j : ℕ) (h : j < N), colH (mu ⟨j, by omega⟩) c < colH (mu ⟨j + 1, by omega⟩) c →
    LL.vec ⟨j, h⟩ = true ∧ colH (mu ⟨j + 1, by omega⟩) c = colH (mu ⟨j, by omega⟩) c + 1
  fall : ∀ (j : ℕ) (h : j < N), colH (mu ⟨j + 1, by omega⟩) c < colH (mu ⟨j, by omega⟩) c →
    LL.vec ⟨j, h⟩ = false ∧ colH (mu ⟨j, by omega⟩) c = colH (mu ⟨j + 1, by omega⟩) c + 1
  start : 1 ≤ c → colH (mu ⟨0, by omega⟩) c = 0
  dual : ¬ 1 ≤ c → ∀ (j : ℕ) (h : j ≤ N), r < colH (mu ⟨j, by omega⟩) c
end Col
end Formalism.MainNotions.LemmaBAlt


