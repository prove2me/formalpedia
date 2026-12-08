-- Prove2me | Definitions.hex_8b.hex_16.Def_BombieriLangConjecture_Arithmetic_Special_IsPointOf
-- name    : BombieriLangConjecture_Arithmetic_Special_IsPointOf
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:31.546422+00:00
-- url     : https://prove2.me/theorems/8b16600e-132d-5b3e-ba2d-b4db8b23a07c
-- title:
--   Point of a model
-- statement:
--   A nonzero tuple $y$ over a field such that every homogeneous polynomial vanishing on the model's coordinates also vanishes on $y$.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:161

import Mathlib
import Definitions.hex_ca.hex_b4.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_Model

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
noncomputable section
open MvPolynomial Arithmetic.VojtaInequality Arithmetic.VojtaInequality.SchemeSetting NumberField Module
namespace Arithmetic.Special
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def IsPointOf (Y : Model k K) {F : Type} [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 → aeval y G = 0


