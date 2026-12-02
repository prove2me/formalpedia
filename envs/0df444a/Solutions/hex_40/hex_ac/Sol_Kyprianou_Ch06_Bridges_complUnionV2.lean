-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.complUnionV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:15:06.611185+00:00
-- url     : https://prove2.me/submissions/935903c8-ebcf-4dd8-9660-585e72838985

import Mathlib
set_option autoImplicit false
open Set

theorem solution {a : Type} (A B : Set a) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  exact Set.compl_union A B
