-- Prove2me | Definitions.hex_ca.hex_b4.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_Model
-- name    : BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_Model
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:46.476222+00:00
-- url     : https://prove2.me/theorems/cab4fde1-3410-578f-8ccb-b48751d87b4f
-- title:
--   Model of a field extension
-- statement:
--   A structure with a coordinate tuple $x$ in $K$ whose first entry is 1, with all entries nonzero, that generates $K$ over $k$.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:64

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial

structure Model (k K : Type) [Field k] [Field K] [Algebra k K] where
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin k (Set.range x) = ⊤


