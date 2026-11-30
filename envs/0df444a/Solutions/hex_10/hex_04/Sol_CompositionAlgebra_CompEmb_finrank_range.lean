-- Prove2me | solution 1 for CompositionAlgebra.CompEmb.finrank_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:23:24.320248+00:00
-- url     : https://prove2.me/submissions/a4045b75-b5e0-4aa3-9d60-c353bb6e6bfb

import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification

set_option autoImplicit true
set_option linter.style.longLine false
open scoped Quaternion
open CompositionAlgebra
universe u v w
open CompositionAlgebra.CompEmb
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]
variable {D : Type v} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D]
omit [Nontrivial C]
namespace CompositionAlgebra.CompEmb
theorem _root_.solution (f : CompEmb D C) :
    Module.finrank ℝ (LinearMap.range f.toLinearMap) = Module.finrank ℝ D :=
  LinearMap.finrank_range_of_inj f.injective
end CompositionAlgebra.CompEmb
