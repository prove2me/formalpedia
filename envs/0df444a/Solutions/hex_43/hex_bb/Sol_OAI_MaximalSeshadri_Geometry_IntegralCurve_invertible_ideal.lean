-- Prove2me | solution 1 for OAI.MaximalSeshadri.Geometry.IntegralCurve.invertible_ideal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:07:15.474201+00:00
-- url     : https://prove2.me/submissions/c1cba2fa-fbac-4495-9bb3-9fbbca1070ff

import Theorems.hex_74.hex_78.Thm_OAI_MaximalSeshadri_Geometry_IntegralCurve_invertible_ideal_s01
import Mathlib
import Definitions.hex_7e.hex_11.Def_MaximalSeshadriConstants
import Definitions.hex_28.hex_e5.Def_SeshadriPrelim6

namespace OAI

section

namespace MaximalSeshadri.LocalCurve
noncomputable section

end
end MaximalSeshadri.LocalCurve

namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.ProjectiveBertini


theorem _root_.solution (S : Surface) (C : IntegralCurve S) :
    InvertiblePullbackIdeal C.embedding.ker (𝟙 S.scheme) := by
  first
  | exact _root_.OAI.MaximalSeshadri.Geometry.IntegralCurve.invertible_ideal_s01 S C
  | apply _root_.OAI.MaximalSeshadri.Geometry.IntegralCurve.invertible_ideal_s01 <;> assumption

end
end MaximalSeshadri.Geometry
end
end OAI

