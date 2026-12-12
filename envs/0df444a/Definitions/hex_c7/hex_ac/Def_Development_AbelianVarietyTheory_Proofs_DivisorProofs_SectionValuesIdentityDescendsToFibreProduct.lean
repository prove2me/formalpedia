-- Prove2me | Definitions.hex_c7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValuesIdentityDescendsToFibreProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValuesIdentityDescendsToFibreProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:18:15.543172+00:00
-- url     : https://prove2.me/theorems/c7ac1e02-8b28-5df3-880e-2dd6fbe02b90
-- title:
--   Section Values Identity Descends To Fibre Product
-- statement:
--   Definitions and structural lemmas for Section Values Identity Descends To Fibre Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionValuesIdentityDescendsToFibreProduct.lean

import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_09.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointFlatOfModificationOfDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum.ValDescent
end GlobalTheory.Mum.ValDescent


