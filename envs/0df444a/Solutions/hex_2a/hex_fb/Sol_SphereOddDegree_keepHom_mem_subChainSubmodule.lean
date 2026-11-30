-- Prove2me | solution 1 for SphereOddDegree.keepHom_mem_subChainSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:05:44.277885+00:00
-- url     : https://prove2.me/submissions/52e2b0b4-8bfe-412b-89c1-e723a5109408

import Definitions.hex_ee.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubordinateChains
import Mathlib
import Definitions.hex_57.hex_1b.Def_NRR_OddSphereDegree_AlgebraicTopology_CoordinateProjection
import Theorems.hex_63.hex_2e.Thm_SphereOddDegree_keepHom_generator
import Theorems.hex_af.hex_44.Thm_SphereOddDegree_subChainSubmodule_induction


set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} {S T : Set X}
    [DecidablePred (IsSubordinate (X := X) S (n := n))]
    {c : singularChainGroup R X n} (hc : c ∈ subChainSubmodule R X T n) :
    (keepHom R X (IsSubordinate S)).hom c ∈ subChainSubmodule R X (S ∩ T) n := by
  refine subChainSubmodule_induction (S := T)
    (p := fun x => (keepHom R X (IsSubordinate S)).hom x ∈ subChainSubmodule R X (S ∩ T) n)
    ?_ ?_ ?_ ?_ hc
  · intro σ hσ
    rw [keepHom_generator]
    by_cases hS : IsSubordinate S σ
    · rw [if_pos hS]
      exact chainGenerator_mem_subChainSubmodule (Set.subset_inter hS hσ)
    · rw [if_neg hS]
      exact Submodule.zero_mem _
  · show (keepHom R X (IsSubordinate S)).hom 0 ∈ _
    rw [map_zero]; exact Submodule.zero_mem _
  · intro x y hx hy
    show (keepHom R X (IsSubordinate S)).hom (x + y) ∈ _
    rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro a x hx
    show (keepHom R X (IsSubordinate S)).hom (a • x) ∈ _
    rw [map_smul]; exact Submodule.smul_mem _ _ hx
end SphereOddDegree
