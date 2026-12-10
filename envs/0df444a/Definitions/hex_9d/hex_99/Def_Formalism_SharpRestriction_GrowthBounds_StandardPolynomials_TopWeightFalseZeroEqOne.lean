-- Prove2me | Definitions.hex_9d.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopWeightFalseZeroEqOne
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopWeightFalseZeroEqOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T04:59:40.511787+00:00
-- url     : https://prove2.me/theorems/9d99394f-1412-5df4-a820-f14c973e3e48
-- title:
--   Top Weight False Zero Eq One
-- statement:
--   Definitions and structural lemmas for Top Weight False Zero Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopWeightFalseZeroEqOne.lean

import Definitions.hex_cb.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDVariableLastEqTopEnd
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
open Formalism.MainNotions.G MvPolynomial
section
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}
def tgHD (L : LvDat C0 CE1 CE2 mu X β) (j : Fin (numSeg X.TT)) (ju : Fin (X.seg C0 CE1 CE2 j).t → ℕ)
    (du : Fin (2 * segS X.TT j + 1) → ℕ) (ω : (X.TT × Bool) × Fin (X.m + 1) → ℕ) : ℕ :=
  (∑ i : Fin (segS X.TT j), (X.seg C0 CE1 CE2 j).P X.p i *
    ((jE (X.seg C0 CE1 CE2 j) ju i.val + du (chW i)) * ω ((topOdd X j i, true), Fin.succ 0) +
      (jE (X.seg C0 CE1 CE2 j) ju i.val + du (chE i)) * ω ((topOdd X j i, false), Fin.succ 0))) +
  (L.jp j * (ω ((topEnd X j, true), Fin.succ 0) + ω ((topEnd X j, false), Fin.succ 0)) +
    du (chU _) * ω ((topEnd X j, true), Fin.succ 0))
def tgWM (X : Loc) (j : Fin (numSeg X.TT)) (A : MonH X) (ω : (X.TT × Bool) × Fin (X.m + 1) → ℕ) : ℕ :=
  (∑ i : Fin (segS X.TT j), ∑ c : Fin (X.m + 1),
    (A ((topOdd X j i, true), c) * ω ((topOdd X j i, true), c) + A ((topOdd X j i, false), c) * ω ((topOdd X j i, false), c))) +
  ∑ c : Fin (X.m + 1), (A ((topEnd X j, true), c) * ω ((topEnd X j, true), c) +
    A ((topEnd X j, false), c) * ω ((topEnd X j, false), c))
variable (O : Type) [CommRing O] [IsDomain O]
end
def tgWN (X : Loc) : (X.TT × Bool) × Fin (X.m + 1) → ℕ := fun v =>
  if ((hhLetters X.TT).vec v.1 = true ∧ 1 ≤ v.2.val) ∨ ((hhLetters X.TT).vec v.1 = false ∧ v.2.val < 1) then 1 else 0
end Formalism.MainNotions.ColumnSystems.Pf


