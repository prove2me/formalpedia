-- Prove2me | solution 3 for GroundTheory.Automorphic.IsExpLieAlgebra.mem_smoothFuns
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:30:27.458834+00:00
-- url     : https://prove2.me/submissions/7772040f-71d0-4fb4-9a95-9e81ba1853d6

import Mathlib
import Definitions.hex_51.hex_1a.Def_GroundTheory_AutomorphicForms_GKModules_SmoothVectors
import Definitions.hex_f9.hex_85.Def_GroundTheory_AutomorphicForms_GKModules_RightRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open NormedSpace Set Filter Topology
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem solution {f : G → F} : f ∈ h.smoothFuns (F := F) ↔ h.IsSmoothFun f := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold h.IsSmoothFun; first | tauto | simp_all | grind | aesop)
