-- Prove2me | solution 1 for P2M_GlobalTheory_ExpUniqCh0_map_id__9a34525ec904
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:19:02.010379+00:00
-- url     : https://prove2.me/submissions/ef43880b-e49c-4f84-a952-9692bfcb51ca

import Mathlib
set_option autoImplicit false
theorem solution {S : Type} [CommRing S]
  {W : Type} [AddCommGroup W] [Module S W] [Module Sᵐᵒᵖ W] [IsCentralScalar S W] :
    TrivSqZeroExt.map (LinearMap.id : W →ₗ[S] W) = AlgHom.id S (TrivSqZeroExt S W) := by
  ext <;> simp
