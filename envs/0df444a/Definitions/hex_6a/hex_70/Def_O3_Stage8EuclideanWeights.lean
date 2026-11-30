-- Prove2me | Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
-- name    : O3_Stage8EuclideanWeights
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:11:16.101495+00:00
-- url     : https://prove2.me/theorems/6a7013c8-26ef-49fe-963a-d8c46e1c6d4d
-- title:
--   Stage8 Euclidean Weights
-- statement:
--   Definitions and structural lemmas for Stage8 Euclidean Weights, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanWeights.lean

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
set_option autoImplicit true
namespace O3
noncomputable def euclideanA : ℕ → ℝ
  | 0 => 0
  | k + 1 => euclideanA k + euclideanWeight (euclideanA k)
end O3


