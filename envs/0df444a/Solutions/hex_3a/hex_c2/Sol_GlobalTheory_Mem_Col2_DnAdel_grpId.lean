-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.DnAdel.grpId
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:14:27.235473+00:00
-- url     : https://prove2.me/submissions/edff6b90-ded2-4377-be46-a87f931d57cd

import Mathlib

theorem solution {G : Type*} [Group G] (a b c d : G) : a * (a⁻¹ * b * c * d⁻¹) * d = b * c := by
  group
