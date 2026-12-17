-- Prove2me | Definitions.hex_6b.hex_49.Def_FbddLow_MemoTable
-- name    : FbddLow_MemoTable
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T00:55:33.518083+00:00
-- url     : https://prove2.me/theorems/6b495b50-0352-5782-8554-a09b35ba37db
-- title:
--   Three-dimensional finite-field memoization layers
-- statement:
--   The type $\operatorname{MemoLayer}$ is an array of arrays of arrays of elements of the field $\mathbb F_2$. It is a dynamically shaped representation of a memoization layer; dimensions and validity conditions are not enforced by this type alone.
-- source:
--   Original P10 low-degree sparse-FBDD formalization using the public SparseBDD model https://prove2.me/definitions/84e421ab-4c17-590e-adbe-adf1cfc4211c .

import Definitions.hex_cd.hex_36.Def_FbddLow_Restricted

@[expose] public section

namespace FbddLow

abbrev MemoLayer := Array (Array (Array SparseBDD.F))
























end FbddLow


