-- Prove2me | Definitions.hex_51.hex_3d.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsBigBy
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsBigBy
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:45.899764+00:00
-- url     : https://prove2.me/theorems/513d111f-0e17-509a-a7ab-322a7ac85bb1
-- title:
--   Divisor made big by sections
-- statement:
--   A predicate saying a divisor $A$ is big witnessed by $m$ and sections $\sigma$, with the first section nonzero and the ratios of the others to it algebraically independent.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:237

import Mathlib
import Definitions.hex_d1.hex_b6.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsSection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open NumberField Module
namespace Variety
variable {k : Type} [Field k] [NumberField k] (V : Variety k)
variable {V} {q s : ℕ}

def Divisor.IsBigBy (A : V.Divisor) (m : ℕ) (σ : Fin (V.dim + 1) → V.K) : Prop :=
  0 < m ∧ σ 0 ≠ 0 ∧ (∀ l, A.IsSection m (σ l)) ∧ AlgebraicIndependent k fun l : Fin V.dim => σ l.succ / σ 0


