-- Prove2me | Definitions.hex_41.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymbolEq
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymbolEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:13:57.822898+00:00
-- url     : https://prove2.me/theorems/418e6b26-fdf6-4f44-a089-b14c3e3d064f
-- title:
--   Symbol Eq
-- statement:
--   Definitions and structural lemmas for Symbol Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SymbolEq.lean

import Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
namespace Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ} {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ}
def Jc (nu : ℕ → ℤ) (N : ℕ) (c : ℤ) (I'' : Finset (Fin K)) : Finset (Fin (1 + K)) :=
  joinI (fun _ => if 1 ≤ c ∧ c ≤ nu (N + 1) then ({0} : Finset (Fin 1)) else ∅) (fun _ => I'') c
end Formalism.MainNotions.ColumnSystems.Pf.Col


