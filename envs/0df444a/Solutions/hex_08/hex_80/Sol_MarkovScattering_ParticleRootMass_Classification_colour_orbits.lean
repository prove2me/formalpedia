-- Prove2me | solution 1 for MarkovScattering.ParticleRootMass.Classification.colour_orbits
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:27:58.404413+00:00
-- url     : https://prove2.me/submissions/287da8ad-5a42-4045-b494-d45758dee0b2

import Definitions.hex_78.hex_02.Def_MarkovScattering_D5RestClassification

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
open MarkovScattering.ParticleD5 MarkovScattering.ParticleRootMass MarkovScattering.ParticleRootMass.Classification Matrix
noncomputable section

theorem solution : ∀ x y : Port, channel x.1 = channel y.1 ↔ ∃ k, swapColour k x = y := by decide
