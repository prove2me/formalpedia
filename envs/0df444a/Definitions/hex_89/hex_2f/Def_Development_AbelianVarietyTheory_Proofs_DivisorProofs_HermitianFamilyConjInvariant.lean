-- Prove2me | Definitions.hex_89.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFamilyConjInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFamilyConjInvariant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T22:30:25.581091+00:00
-- url     : https://prove2.me/theorems/892fd077-c03f-5b3d-a34b-b11099cff8c1
-- title:
--   Hermitian Family Conj Invariant
-- statement:
--   Definitions and structural lemmas for Hermitian Family Conj Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFamilyConjInvariant.lean

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_a8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraMetricConjEmbeddingEqConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.ArchMetricCompare GlobalTheory.LieHt
open scoped ComplexOrder
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.LieHt.SemiFibConj
open GlobalTheory.ConjUnif GlobalTheory.CM.LieMetricConj
variable {K : Type} [Field K] [NumberField K]
end GlobalTheory.LieHt.SemiFibConj


