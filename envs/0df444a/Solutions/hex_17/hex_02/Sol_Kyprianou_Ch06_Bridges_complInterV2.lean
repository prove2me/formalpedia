-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.complInterV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:13:37.013242+00:00
-- url     : https://prove2.me/submissions/97783d0a-f391-4bc6-b12b-db1a078c5afb

import Mathlib
set_option autoImplicit false
open Set

theorem solution {a : Type} (A B : Set a) : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  exact Set.compl_inter A B
