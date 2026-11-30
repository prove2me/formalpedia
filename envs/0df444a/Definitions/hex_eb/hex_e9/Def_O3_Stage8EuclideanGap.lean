-- Prove2me | Definitions.hex_eb.hex_e9.Def_O3_Stage8EuclideanGap
-- name    : O3_Stage8EuclideanGap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:14:11.873134+00:00
-- url     : https://prove2.me/theorems/ebe940ae-6b1c-419b-b27c-985d3eee6faa
-- title:
--   Stage8 Euclidean Gap
-- statement:
--   Definitions and structural lemmas for Stage8 Euclidean Gap, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanGap.lean

import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
import Definitions.hex_e2.hex_0a.Def_O3_Stage8EuclideanRadius
set_option autoImplicit true
namespace O3
def EuclideanGapStatement : Prop :=
  ∀ (d : ℕ) (P : AdmissibleInstance d 2) (M D : ℝ) (m : ℕ),
    0 < M → 1 ≤ m → EuclideanEstimateAccepted P M m → P.radius ≤ D →
      euclideanA m * P.f (euclideanEstimateState P M m).accelerated ≤
          euclideanEstimateMinimum P M m ∧
      ∀ xstar, xstar ∈ MinimizerSet P.f →
        P.f (euclideanEstimateState P M m).accelerated - P.f xstar ≤
            M * D ^ 2 / (2 * euclideanA m) ∧
        P.f (euclideanEstimateState P M m).accelerated - P.f xstar ≤
            2 * M * D ^ 2 / ((m : ℝ) + 1) ^ 2
end O3


