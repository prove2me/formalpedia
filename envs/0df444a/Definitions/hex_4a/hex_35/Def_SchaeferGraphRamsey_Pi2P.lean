-- Prove2me | Definitions.hex_4a.hex_35.Def_SchaeferGraphRamsey_Pi2P
-- name    : SchaeferGraphRamsey_Pi2P
-- status  : Definition
-- author  : @LG
-- created : 2026-12-04T22:34:25.218213+00:00
-- url     : https://prove2.me/theorems/4a35af68-e1c9-5270-9aae-4dcd7056ee52
-- title:
--   The class $\Pi_2^p$ and completeness in Cook’s language model
-- statement:
--   Define $\Pi_2^p$ as the class of languages whose complements lie in the existing Cook-style $\Sigma_2^p$ class. Define hardness by polynomial-time many-one reductions from every language in the class over any finite nonempty alphabet, and completeness as membership plus hardness. This is the standard complement-dual form of the universal-existential second polynomial-hierarchy level used by Schaefer.
-- source:
--   Schaefer, §2; Arora–Barak, Computational Complexity: A Modern Approach, Definition 5.1; based on the platform’s CookPvsNP and Sigma2P definitions.

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P

namespace SchaeferGraphRamsey

/-- The class `Π₂ᵖ`, defined as the complements of languages in the platform's `Σ₂ᵖ` model. -/
def Pi2P (Sym : Type) [Fintype Sym] : Set (CookPvsNP.Lang Sym) :=
  { L | Lᶜ ∈ BudgetCoreExchange.Sigma2P Sym }

/-- `Π₂ᵖ`-hardness under polynomial-time many-one reductions over every finite nonempty alphabet. -/
def Pi2Hard {Sym : Type} (L : CookPvsNP.Lang Sym) : Prop :=
  ∀ (Sym' : Type) [Fintype Sym'] [Nonempty Sym'] (L' : CookPvsNP.Lang Sym'),
    L' ∈ Pi2P Sym' → CookPvsNP.PolyReducible L' L

/-- `Π₂ᵖ`-completeness: membership together with hardness under polynomial-time many-one reductions. -/
def Pi2Complete {Sym : Type} [Fintype Sym] (L : CookPvsNP.Lang Sym) : Prop :=
  L ∈ Pi2P Sym ∧ Pi2Hard L

end SchaeferGraphRamsey


