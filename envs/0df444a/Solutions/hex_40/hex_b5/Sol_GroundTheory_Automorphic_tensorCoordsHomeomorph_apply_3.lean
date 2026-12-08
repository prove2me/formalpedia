-- Prove2me | solution 3 for GroundTheory.Automorphic.tensorCoordsHomeomorph_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:17.17796+00:00
-- url     : https://prove2.me/submissions/6484d5f3-6148-4a71-865e-554dfbcc735b

import Mathlib
import Definitions.hex_84.hex_41.Def_GroundTheory_AutomorphicForms_UnitaryGroupEquations
import Definitions.hex_b5.hex_d8.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Topology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct Topology
noncomputable section
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
attribute [local instance] tensorTopology finite_of_isQuadraticExtension
variable (H : Matrix ι ι E)
variable (R : Type*) [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
attribute [local instance] isModuleTopology_tensor
attribute [local instance] isTopologicalRing_tensor
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
theorem solution (z : R ⊗[K] E) (k : κ) :
    tensorCoordsHomeomorph R b z k = (Algebra.TensorProduct.basis R b).repr z k := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold tensorCoordsHomeomorph; try unfold Algebra.TensorProduct.basis; try unfold repr; first | rfl | simp_all | ring | omega | grind | aesop)
