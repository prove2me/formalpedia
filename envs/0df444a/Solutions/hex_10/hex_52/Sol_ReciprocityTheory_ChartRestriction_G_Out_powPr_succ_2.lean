-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Out.powPr_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:25.691547+00:00
-- url     : https://prove2.me/submissions/5becb8c6-6cc6-43d1-8cf7-f1d405ccf71e

import Definitions.hex_dc.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubicalPullBaseChangeSt
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out
open Semi
variable {S : Scheme.{0}}
theorem solution (G : Over S) (n : ℕ) (i : Fin n) :
    powPr G (n := n + 1) i.succ = snd _ _ ≫ powPr G i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
