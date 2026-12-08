-- Prove2me | Definitions.hex_e7.hex_76.Def_EffectiveMordell_JointStatement
-- name    : EffectiveMordell_JointStatement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:00:07.807072+00:00
-- url     : https://prove2.me/theorems/e7768fc5-2033-54e2-ae3d-309ae0873195
-- title:
--   Effective Mordell joint statement
-- statement:
--   A Prop: for plane curve polynomials over number fields with a smooth model of genus at least 2, rational points satisfy an explicit height bound in terms of degree and coefficient height.
-- source:
--   alpo.ge/statements_only, EffectiveMordell.lean:113

import Mathlib
import Definitions.hex_9d.hex_df.Def_EffectiveMordell_Arithmetic_CurveHeights_Plane_v2
import Definitions.hex_31.hex_9e.Def_EffectiveMordell_HasModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveMordell

open NumberField Polynomial in
def JointStatement : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Common.Arithmetic.PlaneModel.AlgebraicNumbers)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    HasModel (MvPolynomial.map i G) → (∀ m, Common.AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      Common.AbcStatement.absoluteLogHeight (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)


