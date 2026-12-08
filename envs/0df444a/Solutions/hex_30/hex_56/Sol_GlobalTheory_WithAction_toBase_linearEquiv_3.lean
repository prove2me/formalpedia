-- Prove2me | solution 3 for GlobalTheory.WithAction.toBase_linearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:59:57.135929+00:00
-- url     : https://prove2.me/submissions/21a8a59b-9cdb-4733-a69b-a821bf9b6cc7

import Mathlib
import Definitions.hex_c1.hex_72.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_SubsingletonOfSubsingletonFreeSheaf
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ToAbSheafPreservesFiniteLimits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
universe w v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}}
open GlobalTheory.WithAction
variable {A M N : Type*} [CommRing A] [AddCommGroup M] [AddCommGroup N]
  (ρ : A →+* AddMonoid.End M) (σ : A →+* AddMonoid.End N)
variable (R : Type*) [CommRing R] [Algebra R A]
theorem solution (f : M ≃+ N) (h : ∀ a x, f (ρ a x) = σ a (f x)) (x : WithAction ρ) :
    toBase σ (linearEquiv ρ σ R f h x) = f (toBase ρ x) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold toBase; try unfold linearEquiv; first | rfl | ring | abel | norm_num | simp_all | grind)
