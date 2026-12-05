-- Prove2me | solution 1 for OAI.MaximalSeshadri.Geometry.Surface.H0_finite
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:07:12.012122+00:00
-- url     : https://prove2.me/submissions/08284e86-9bfb-467f-b314-581a72ab2233

import Theorems.hex_f9.hex_54.Thm_OAI_MaximalSeshadri_Geometry_Surface_H0_finite_s01
import Mathlib
import Definitions.hex_7e.hex_11.Def_MaximalSeshadriConstants
import Definitions.hex_28.hex_e5.Def_SeshadriPrelim6

namespace OAI

section

namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective


theorem _root_.solution (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (L : LineBundle S.scheme) :
    letI := Module.compHom (cohomology L.sheaf 0) (baseScalars S.structureMap)
    Module.Finite ℂ (cohomology L.sheaf 0) := by
  first
  | exact _root_.OAI.MaximalSeshadri.Geometry.Surface.H0_finite_s01 S A hA L
  | apply _root_.OAI.MaximalSeshadri.Geometry.Surface.H0_finite_s01 <;> assumption

end
end MaximalSeshadri.Geometry
end
end OAI

