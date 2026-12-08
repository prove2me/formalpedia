-- Prove2me | Definitions.hex_19.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionBasisDomainRelation
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionBasisDomainRelation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T06:56:33.052726+00:00
-- url     : https://prove2.me/theorems/1931a9dd-cc55-5e3c-b219-3798a5fc04ed
-- title:
--   Section Basis Domain Relation
-- statement:
--   Definitions and structural lemmas for Section Basis Domain Relation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SectionBasisDomainRelation.lean

import Mathlib
import Definitions.hex_4d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinOfIsPull
import Definitions.hex_6c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionPowerCalculusGeometricFibre
import Definitions.hex_15.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisRecombinationInvertibleMatrixTrait
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LN GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


