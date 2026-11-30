-- Prove2me | Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:34:10.684243+00:00
-- url     : https://prove2.me/theorems/b3aa7850-d038-57cf-9c64-25f01a927b50
-- title:
--   Recursion With Densities
-- statement:
--   Definitions and structural lemmas for Recursion With Densities, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean

import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.PolBridge
section YC
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]
def vWt (LL : ChainLetters N) (j : ℕ) (a : Fin N) : ℕ := if LL.vec a = true ∧ (a : ℕ) < j then 1 else 0
def tcPairP (K : Type) [CommRing K] {N r : ℕ} (a a' : Fin N) : MvPolynomial (Fin N × Fin r) K := ∑ c, X (a, c) * X (a', c)
def pWt (j : ℕ) (a a' : Fin N) : ℕ := if (a : ℕ) < j ∧ ¬ (a' : ℕ) < j then 1 else 0
end YC
end Formalism.MainNotions.ColumnSystems.Pf


