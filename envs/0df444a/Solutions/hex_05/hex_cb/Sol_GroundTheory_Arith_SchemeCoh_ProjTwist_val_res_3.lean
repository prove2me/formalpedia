-- Prove2me | solution 3 for GroundTheory.Arith.SchemeCoh.ProjTwist.val_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:53:20.537482+00:00
-- url     : https://prove2.me/submissions/54787884-c7eb-4fc2-a3b0-f7024cd45204

import Mathlib
import Definitions.hex_b7.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry TopCat TopologicalSpace CategoryTheory Opposite
universe u
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
open GroundTheory.Arith.SchemeCoh.ProjTwist
variable {𝒜} {k : ℤ} {U V : (Proj 𝒜).Opens}
theorem solution (h : V ≤ U) (s : Γ(twistingSheaf 𝒜 k, U)) (x : V) :
    val ((twistingSheaf 𝒜 k).presheaf.map (homOfLE h).op s) x = val s ⟨x.1, h x.2⟩ := by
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
  | (try unfold val; try unfold twistingSheaf; try unfold presheaf.map; first | rfl | simp_all | ring | omega | grind | aesop)
