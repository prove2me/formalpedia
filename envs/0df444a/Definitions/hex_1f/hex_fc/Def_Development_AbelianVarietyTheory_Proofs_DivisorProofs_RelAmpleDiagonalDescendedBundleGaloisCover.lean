-- Prove2me | Definitions.hex_1f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleDiagonalDescendedBundleGaloisCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleDiagonalDescendedBundleGaloisCover
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T22:40:03.922793+00:00
-- url     : https://prove2.me/theorems/1ffc60fd-c950-465c-9ea2-7e977e39f3c7
-- title:
--   Rel Ample Diagonal Descended Bundle Galois Cover
-- statement:
--   Definitions and structural lemmas for Rel Ample Diagonal Descended Bundle Galois Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelAmpleDiagonalDescendedBundleGaloisCover.lean

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FiniteAmpleFP
open Polynomial CategoryTheory GlobalTheory.FiniteAmple
section Algebra
variable {A B : Type} [CommRing A] [CommRing B]
end Algebra
section Geometry
open AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LBGerm
variable {X Y : Scheme.{0}} (f : Y ⟶ X)
end Geometry
end GlobalTheory.FiniteAmpleFP
namespace GlobalTheory.HeckeAmple
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory
end GlobalTheory.HeckeAmple


