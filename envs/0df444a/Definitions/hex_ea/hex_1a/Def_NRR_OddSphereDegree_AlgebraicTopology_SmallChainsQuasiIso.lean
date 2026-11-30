-- Prove2me | Definitions.hex_ea.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsQuasiIso
-- name    : NRR_OddSphereDegree_AlgebraicTopology_SmallChainsQuasiIso
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:46:15.060611+00:00
-- url     : https://prove2.me/theorems/ea1a13aa-3987-5c89-814d-9f8965c4f4bf
-- title:
--   Small Chains Quasi Iso
-- statement:
--   Definitions and structural lemmas for Small Chains Quasi Iso, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsQuasiIso.lean

import Mathlib
import Definitions.hex_61.hex_cd.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologySurjectivity
import Definitions.hex_0c.hex_34.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologyInjectivity
import Theorems.hex_d1.hex_c2.Thm_SphereOddDegree_smallChainsInclusion_injective_on_homology
import Theorems.hex_83.hex_16.Thm_SphereOddDegree_smallChainsInclusion_surjective_on_homology

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
theorem smallChainsInclusion_bijective_on_homology
    (R : Type) [CommRing R] (X : TopCat.{0}) (𝒰 : OpenCoverData X) (n : ℕ) :
    Function.Bijective (homologyMapInDegree (smallChainsInclusion R X 𝒰) n) :=
  ⟨smallChainsInclusion_injective_on_homology R X 𝒰 n,
    smallChainsInclusion_surjective_on_homology R X 𝒰 n⟩
theorem smallChains_inclusion_homology_iso
    (R : Type) [CommRing R] (X : TopCat.{0}) (𝒰 : OpenCoverData X) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (smallChainsInclusion R X 𝒰) n) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    (smallChainsInclusion_bijective_on_homology R X 𝒰 n)
noncomputable def smallChains_homologyIso
    (R : Type) [CommRing R] (X : TopCat.{0}) (𝒰 : OpenCoverData X) (n : ℕ) :
    (smallChainComplex R X 𝒰).homology n ≅ (singularChainComplex R X).homology n :=
  haveI : IsIso (HomologicalComplex.homologyMap (smallChainsInclusion R X 𝒰) n) :=
    smallChains_inclusion_homology_iso R X 𝒰 n
  asIso (HomologicalComplex.homologyMap (smallChainsInclusion R X 𝒰) n)
instance smallChains_inclusion_quasiIso
    (R : Type) [CommRing R] (X : TopCat.{0}) (𝒰 : OpenCoverData X) :
    QuasiIso (smallChainsInclusion R X 𝒰) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact smallChains_inclusion_homology_iso R X 𝒰 i
end SphereOddDegree


