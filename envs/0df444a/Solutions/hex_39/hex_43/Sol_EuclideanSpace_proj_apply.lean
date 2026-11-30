-- Prove2me | solution 1 for EuclideanSpace.proj_apply
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T12:58:21.627672+00:00
-- url     : https://prove2.me/submissions/81b80ff6-e45a-41cd-8625-e09783fdf7b2

import Mathlib

open WithLp ENNReal

set_option autoImplicit false

theorem solution {ι 𝕜 : Type*} [RCLike 𝕜] {i : ι} (x : EuclideanSpace 𝕜 ι) :
    EuclideanSpace.proj i x = x i := by
  rfl
