-- Prove2me | solution 1 for GlobalTheory.CatH.oneH_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:15:24.308669+00:00
-- url     : https://prove2.me/submissions/1ca6fd19-8eb6-475a-b0ef-05d9b62e5c70

import Mathlib
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe v u v' u'
open GlobalTheory GlobalTheory.CatH
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable {F : C ⥤ ModuleCat.{0} R}
variable (μ : Mult F)
namespace GlobalTheory.CatH
theorem _root_.solution (s : ComposableArrows C 0) (h : μ.one (s.obj (Fin.last 0)) ≠ 0) : oneH μ ≠ 0 := by
  intro h0
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 h0
  have h2 : (oneZ μ : Cn F 0) = 0 := (Submodule.mem_bot R).1 h1
  exact h (congrFun h2 s)
end GlobalTheory.CatH
