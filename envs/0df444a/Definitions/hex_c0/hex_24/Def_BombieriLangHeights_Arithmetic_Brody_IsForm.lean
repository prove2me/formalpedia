-- Prove2me | Definitions.hex_c0.hex_24.Def_BombieriLangHeights_Arithmetic_Brody_IsForm
-- name    : BombieriLangHeights_Arithmetic_Brody_IsForm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:32.692485+00:00
-- url     : https://prove2.me/theorems/c0247c43-67fc-5b47-93d8-6f9d07832e69
-- title:
--   Bounded homogeneous form
-- statement:
--   Holds when a polynomial is weighted homogeneous of degree $e$ and satisfies the size bound with parameter $g$.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:284

import Mathlib
import Definitions.hex_6b.hex_4e.Def_BombieriLangHeights_AbcStatement_Pair
import Definitions.hex_25.hex_b7.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_Bounded

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.Brody
open MvPolynomial NumberField Module Height IsDedekindDomain Filter
variable {M r s : ℕ}

def IsForm (g e : ℕ) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : Prop :=
  P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e ∧ Common.Arithmetic.VojtaInequality.EffectiveForm.Bounded g P


