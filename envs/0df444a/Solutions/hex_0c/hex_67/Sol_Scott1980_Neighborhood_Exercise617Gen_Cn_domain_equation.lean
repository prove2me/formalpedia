-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise617Gen.Cn_domain_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:10:41.650766+00:00
-- url     : https://prove2.me/submissions/4e4b3619-2eb7-4e41-bfa3-bd6c0c84a07a

import Definitions.hex_5a.hex_f0.Def_Scott1980_Neighborhood_Exercise617
import Definitions.hex_63.hex_c6.Def_Scott1980_Neighborhood_Exercise617Gen

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise617Gen
set_option linter.unusedSectionVars false
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
variable {A : Type} [DecidableEq A]
namespace Scott1980.Neighborhood.Exercise617Gen
theorem _root_.solution (A : Type) [DecidableEq A] [Inhabited A] :
    Cn A ≅ᴰ CCn A := ⟨ccEquiv⟩
end Scott1980.Neighborhood.Exercise617Gen
