-- Prove2me | solution 1 for GlobalTheory.LatAway.mapRingHom_comp_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:36:59.496658+00:00
-- url     : https://prove2.me/submissions/74a10177-9efb-48e8-b302-d376356757f2

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) :
    (RingOfIntegers.mapRingHom (σ : E →+* E)).comp (algebraMap (𝓞 F) (𝓞 E)) = algebraMap (𝓞 F) (𝓞 E) := by
  ext x
  exact σ.commutes (x : F)
