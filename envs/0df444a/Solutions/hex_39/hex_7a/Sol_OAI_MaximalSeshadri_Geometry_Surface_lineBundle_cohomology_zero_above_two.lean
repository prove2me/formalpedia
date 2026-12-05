-- Prove2me | solution 1 for OAI.MaximalSeshadri.Geometry.Surface.lineBundle_cohomology_zero_above_two
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:07:15.692862+00:00
-- url     : https://prove2.me/submissions/4cd9e914-a87b-411e-b973-c5059cabfbc5

import Theorems.hex_45.hex_7d.Thm_OAI_MaximalSeshadri_Geometry_Surface_lineBundle_cohomology_zero_above_two_s01
import Mathlib
import Definitions.hex_7e.hex_11.Def_MaximalSeshadriConstants
import Definitions.hex_28.hex_e5.Def_SeshadriPrelim6

namespace OAI

section

namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace


theorem _root_.solution (S : Surface)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (L : LineBundle S.scheme)
    (n : ℕ) (x : cohomology L.sheaf (n+3)) : x = 0 := by
  first
  | exact _root_.OAI.MaximalSeshadri.Geometry.Surface.lineBundle_cohomology_zero_above_two_s01 S A hA L n x
  | apply _root_.OAI.MaximalSeshadri.Geometry.Surface.lineBundle_cohomology_zero_above_two_s01 <;> assumption

end
end MaximalSeshadri.Geometry
end
end OAI

