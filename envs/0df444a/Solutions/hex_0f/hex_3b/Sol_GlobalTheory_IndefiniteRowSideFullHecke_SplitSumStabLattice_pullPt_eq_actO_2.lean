-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice.pullPt_eq_actO
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:06:07.957844+00:00
-- url     : https://prove2.me/submissions/24c66a5b-cd3d-4658-87c5-b7f290e9d6e8

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (S T : HSp D) (g : GA D S) (h : GA D T) (t : WO S T) :
    pullPt S T g h t = actO S T g⁻¹ h⁻¹ t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
