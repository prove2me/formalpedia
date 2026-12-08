-- Prove2me | solution 3 for GroundTheory.Automorphic.Parabolic.mem_rightStab
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:54:55.283991+00:00
-- url     : https://prove2.me/submissions/6577d8f1-fd31-48c5-a71e-646b44846abe

import Mathlib
import Definitions.hex_1c.hex_4e.Def_GroundTheory_AutomorphicForms_GeometricLemmaAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Set
variable {G : Type*} [Group G] {W : Type*} [AddCommGroup W] [Module ℂ W]
omit [AddCommGroup W] [Module ℂ W]
theorem solution {f : G → W} {g : G} : g ∈ rightStab f ↔ ∀ x, f (x * g) = f x := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold rightStab; first | tauto | simp_all | grind | aesop)
