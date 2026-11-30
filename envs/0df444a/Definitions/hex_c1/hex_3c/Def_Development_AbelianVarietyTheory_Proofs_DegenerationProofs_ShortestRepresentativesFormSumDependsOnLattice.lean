-- Prove2me | Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ShortestRepresentativesFormSumDependsOnLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ShortestRepresentativesFormSumDependsOnLattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:07:22.437269+00:00
-- url     : https://prove2.me/theorems/c13cb4b4-f23f-580e-b673-fca95578634d
-- title:
--   Shortest Representatives Form Sum Depends On Lattice
-- statement:
--   Definitions and structural lemmas for Shortest Representatives Form Sum Depends On Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ShortestRepresentativesFormSumDependsOnLattice.lean

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
namespace GlobalTheory.OneBasis.ShortSum
variable {X : Type} [AddCommGroup X]
abbrev mulSub (X : Type) [AddCommGroup X] (k : ℕ) : AddSubgroup X := (nsmulAddMonoidHom (α := X) k).range
end GlobalTheory.OneBasis.ShortSum
namespace GlobalTheory.OneBasis
end GlobalTheory.OneBasis


