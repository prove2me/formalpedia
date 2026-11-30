-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.catEps_start
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:18:24.401136+00:00
-- url     : https://prove2.me/submissions/0e69ed92-6992-4e4f-9faf-6deefc0122c2

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.EpsilonNFA
import Definitions.hex_97.hex_77.Def_Scott1980_Neighborhood_Exercise722Cat

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
variable {σ₁ σ₂ : Type}
variable (M₁ : NFA Bool σ₁) (M₂ : NFA Bool σ₂)
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution : (catEps M₁ M₂).start = inl '' M₁.start := rfl
end Scott1980.Neighborhood.Exercise722
