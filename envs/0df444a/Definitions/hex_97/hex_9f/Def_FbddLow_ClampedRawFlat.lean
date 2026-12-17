-- Prove2me | Definitions.hex_97.hex_9f.Def_FbddLow_ClampedRawFlat
-- name    : FbddLow_ClampedRawFlat
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T06:31:30.470385+00:00
-- url     : https://prove2.me/theorems/979f6d98-4d77-53f6-a958-74d8fe18bf61
-- title:
--   Raw flat search with a clamped degree bound
-- statement:
--   Runs the raw flat witness search on two Boolean-list DAG inputs using min d n as the degree threshold and numeric S as its other bound. Its result and counter are exactly those of the underlying raw flat search at that clamped threshold.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_be.hex_4c.Def_FbddLow_BitRawFlat

@[expose] public section

namespace FbddLow







/-- Search with the degree threshold capped at the number of variables. -/
def flatRawWitnessClampedTrace {n s m : ℕ} (left right : List Bool) (d S : ℕ) :
    Option (Option (List Bool)) × ℕ :=
  flatRawWitnessTrace (n := n) (s := s) (m := m) left right (min d n) S







end FbddLow


