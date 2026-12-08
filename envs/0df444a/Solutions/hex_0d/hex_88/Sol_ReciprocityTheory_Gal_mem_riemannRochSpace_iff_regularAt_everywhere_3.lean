-- Prove2me | solution 3 for ReciprocityTheory.Gal.mem_riemannRochSpace_iff_regularAt_everywhere
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:31.673149+00:00
-- url     : https://prove2.me/submissions/252e2933-e3f8-49f1-91fc-005d8a0e42dd

import Mathlib
import Definitions.hex_5d.hex_01.Def_ReciprocityTheory_GaloisValuations_SeparatedDvrSecondCohomologyMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Gal
set_option linter.unusedVariables false
noncomputable section
open Representation
variable {R : Type*} [CommRing R]
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
variable (rho : Representation R G M)
theorem solution (m : M) : m ∈ H0 rho ↔ ∀ g, rho g m = m := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold rho; first | tauto | simp_all | grind | aesop)
