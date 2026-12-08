-- Prove2me | Definitions.hex_01.hex_5f.Def_EffectiveSubspace_ExplicitBounds_SubspaceTheorem_exists_hyperplane_of_singleBound_v2
-- name    : EffectiveSubspace_ExplicitBounds_SubspaceTheorem_exists_hyperplane_of_singleBound_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:49:01.785698+00:00
-- url     : https://prove2.me/theorems/015f528d-cbe4-582a-a58e-2edde781c0c1
-- title:
--   Effective subspace theorem, hyperplane form
-- statement:
--   A statement that if a point has a small product of linear form values and large height beyond an explicit bound, then it lies on a proper hyperplane of a certain kind.
-- source:
--   alpo.ge/statements_only, EffectiveSubspace.lean:61

import Mathlib
import Definitions.hex_7c.hex_b9.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_Frames_v2
import Definitions.hex_10.hex_52.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_leftHandSide_v2
import Definitions.hex_2b.hex_ee.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_listHeight_v2
import Definitions.hex_18.hex_a2.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_singleBound_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveSubspace
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Module

def exists_hyperplane_of_singleBound : Prop := ∀ (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin r → Fin R)
    (fF : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Frames L T fI fF) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : leftHandSide L T fI fF x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x))
    (hlt : singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x),
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)


