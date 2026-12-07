-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.sub_toLinearMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:49.092482+00:00
-- url     : https://prove2.me/submissions/4860d3d1-305f-425a-ac4e-be1d643aac36

import Mathlib
import Definitions.hex_67.hex_6c.Def_ReciprocityTheory_GroupCohomology_IsLowExists
import Definitions.hex_b6.hex_c2.Def_ReciprocityTheory_GroupCohomology_LowNat
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_a9.hex_b3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_FinCoh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open ReciprocityTheory.Coh CategoryTheory
noncomputable section
universe u
variable {R : Type u} [CommRing R]
variable {C : Type u} [CommGroup C] [Fintype C] [TopologicalSpace C] [IsTopologicalGroup C]
  [DiscreteTopology C]
theorem solution (M : TRep R C) (g : C) :
    (Rep.applyAsHom (Rep.of M.rho) g - 𝟙 (Rep.of M.rho)).hom.toLinearMap = M.rho g - LinearMap.id := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
