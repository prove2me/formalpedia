-- Prove2me | solution 2 for GroundTheory.Automorphic.IsExpLieAlgebra.wordOp_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:45:58.599999+00:00
-- url     : https://prove2.me/submissions/7160f412-67c0-4613-8e98-d3982bb779f7

import Mathlib
import Definitions.hex_8f.hex_44.Def_GroundTheory_AutomorphicForms_GKModules_GKModule
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_3c.hex_7b.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ContinuousMultilinearOfFiniteDimensional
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
open scoped ContDiff
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)
theorem solution {k : ℕ} (Y : Fin (k + 1) → 𝔤) (v : E) :
    h.wordOp π Y v = h.derivOp π (Y 0) (h.wordOp π (Fin.tail Y) v) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
