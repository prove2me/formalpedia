-- Prove2me | solution 1 for Scott1980.Neighborhood.Example62Regular.eventuallyPeriodic_iff_isRegular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:57:38.882468+00:00
-- url     : https://prove2.me/submissions/cf159ad1-a249-40c6-bf28-4554b220b12d

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
import Theorems.hex_72.hex_be.Thm_Scott1980_Neighborhood_Example62Regular_treeLang_select
import Theorems.hex_04.hex_64.Thm_Scott1980_Neighborhood_Example62Regular_treeLang_injective

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}
namespace Scott1980.Neighborhood.Example62Regular
theorem _root_.solution (a : Tree n) :
    EventuallyPeriodic a ↔ (treeLang a).IsRegular := by
  have hcomp : (treeLang a).leftQuotient = treeLang ∘ select a :=
    funext fun σ => (treeLang_select a σ).symm
  rw [Language.isRegular_iff_finite_range_leftQuotient, hcomp, Set.range_comp]
  exact (Set.finite_image_iff (treeLang_injective.injOn)).symm
end Scott1980.Neighborhood.Example62Regular
