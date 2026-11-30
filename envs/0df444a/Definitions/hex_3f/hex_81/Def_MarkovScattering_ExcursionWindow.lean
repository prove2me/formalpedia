-- Prove2me | Definitions.hex_3f.hex_81.Def_MarkovScattering_ExcursionWindow
-- name    : MarkovScattering_ExcursionWindow
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:18:30.088137+00:00
-- url     : https://prove2.me/theorems/3f81e88d-6aa9-5342-b42e-d752e8a22160
-- title:
--   Visits to a finite window before positive return
-- statement:
--   Sums the alive mass in a finite window over all steps before the first positive return to the root.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/FiniteReturn.lean#L152-L153

import Definitions.hex_c3.hex_02.Def_MarkovScatteringPlanar_FiniteReturn

namespace MarkovScattering.FiniteReturn
set_option autoImplicit false
open Filter Topology
open MarkovScattering.FiniteReturn
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
def meanVisits (P : Ω → Ω → ℝ) (r : Ω) (B : Finset Ω) : ℝ :=
  ∑' n, ∑ y ∈ B, beforeReturn P r n y
end
end MarkovScattering.FiniteReturn


