-- Prove2me | Definitions.hex_04.hex_be.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Data
-- name    : BombieriLangHeights_Arithmetic_HeightTransfer_Data
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:37.023482+00:00
-- url     : https://prove2.me/theorems/04bed6eb-b001-524e-961b-6bf5ce1696b1
-- title:
--   Data for height transfer
-- statement:
--   Holds when dimension and numbers of polynomials fit within $g$ and the polynomials are homogeneous and bounded.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:207

import Mathlib
import Definitions.hex_6b.hex_4e.Def_BombieriLangHeights_AbcStatement_Pair
import Definitions.hex_25.hex_b7.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_Bounded

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.HeightTransfer
open MvPolynomial NumberField Module Height IsDedekindDomain
variable {M r : ℕ}

def Data (g : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {N : ℕ}
    (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) : Prop :=
  M + r + N ≤ g ∧ (∀ j, (B j).IsHomogeneous (e j) ∧ Common.Arithmetic.VojtaInequality.EffectiveForm.Bounded g (B j)) ∧ ∀ i, Common.Arithmetic.VojtaInequality.EffectiveForm.Bounded g (p i)


