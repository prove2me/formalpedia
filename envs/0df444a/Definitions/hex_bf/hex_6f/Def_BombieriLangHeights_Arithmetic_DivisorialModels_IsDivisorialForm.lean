-- Prove2me | Definitions.hex_bf.hex_6f.Def_BombieriLangHeights_Arithmetic_DivisorialModels_IsDivisorialForm
-- name    : BombieriLangHeights_Arithmetic_DivisorialModels_IsDivisorialForm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:54.840699+00:00
-- url     : https://prove2.me/theorems/bf6f2021-f39a-5bb8-b885-14f50e8d069d
-- title:
--   Divisorial form
-- statement:
--   Holds when, on every divisorial valuation ring compatible with the coordinates, the form divided by a coordinate power and logarithmic Jacobian lies in the ring, with valuation conditions.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:156

import Mathlib
import Definitions.hex_e0.hex_d4.Def_BombieriLangHeights_AbcStatement_Pair_logJacobian
import Definitions.hex_e7.hex_0f.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IsDivisorial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module

def IsDivisorialForm (P : Pair) (m k : ℕ) (f : P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), Common.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
    ∃ u : Fin P.n → P.K, P.logJacobian u ≠ 0 ∧ f / (P.x b ^ k * P.logJacobian u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)


