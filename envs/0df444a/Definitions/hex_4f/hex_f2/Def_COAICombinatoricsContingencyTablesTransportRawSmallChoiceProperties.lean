-- Prove2me | Definitions.hex_4f.hex_f2.Def_COAICombinatoricsContingencyTablesTransportRawSmallChoiceProperties
-- name    : COAICombinatoricsContingencyTablesTransportRawSmallChoiceProperties
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T04:50:33.258764+00:00
-- url     : https://prove2.me/theorems/4ff2d04a-1174-52b7-a6fe-3c90571cff60
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportRawSmallChoiceProperties
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_94.hex_c3.Def_COAICombinatoricsContingencyTablesTransportChoiceContextEnumeration

namespace OAI

/-! # Balanced words are literal bounded physical transversal profiles -/

namespace ContingencyTables.SmallContextEnumeration

open scoped Classical
open SmallContextCoordinates SmallContextFibres SmallGraphProfiles

universe u

variable {I J : Type u}

lemma rawChoice_bounded (small : I → J → Bool) (B : I → J → ℕ) (U : ℕ)
    (hB : ∀ i j,small i j=true → B i j=U) (x : Cells small → Fin (U+1)) :
    ∀ a,rawChoice small U x a ≤ B a.1.val.1 a.1.val.2 :=
  naturalProfile_bounded (choiceProfile small B U hB x)

lemma rawChoice_balanced (small : I → J → Bool) (B : I → J → ℕ) (U : ℕ)
    (hB : ∀ i j,small i j=true → B i j=U) (x : Cells small → Fin (U+1)) :
    Balanced small B (rawChoice small U x) := choiceProfile_balanced small B U hB x

lemma rawChoice_injective (small : I → J → Bool) (U : ℕ) : Function.Injective (rawChoice small U) := by
  intro x y he
  funext a
  exact Fin.ext (congrFun he (a,false))

end ContingencyTables.SmallContextEnumeration

end OAI


