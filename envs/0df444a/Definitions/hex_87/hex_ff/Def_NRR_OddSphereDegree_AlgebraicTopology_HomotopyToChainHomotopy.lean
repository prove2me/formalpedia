-- Prove2me | Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
-- name    : NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:11:53.522529+00:00
-- url     : https://prove2.me/theorems/87ffc4f4-202c-4a20-b085-8d05c4ad6ecb
-- title:
--   Homotopy To Chain Homotopy
-- statement:
--   Definitions and structural lemmas for Homotopy To Chain Homotopy, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyToChainHomotopy.lean

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
namespace SphereOddDegree
noncomputable abbrev singularChainℤ :
    TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)
noncomputable abbrev singularHomologyℤ (n : ℕ) :
    TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
end SphereOddDegree


