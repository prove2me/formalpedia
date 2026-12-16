-- Prove2me | Definitions.hex_1f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisQuotientSmoothBaseChangeIsoClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisQuotientSmoothBaseChangeIsoClosedFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:34:33.198785+00:00
-- url     : https://prove2.me/theorems/1f386aa2-82b3-59cc-9be2-1a6add95a19d
-- title:
--   Galois Quotient Smooth Base Change Iso Closed Fibre
-- statement:
--   Definitions and structural lemmas for Galois Quotient Smooth Base Change Iso Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisQuotientSmoothBaseChangeIsoClosedFibre.lean

import Mathlib
import Definitions.hex_1f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocycleUnit
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantsOfTrivialOnThickeningsStatement
import Definitions.hex_6d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentOpenInvariantSubschemeStatement
import Definitions.hex_fd.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisQuotientAffineOpenSpecInvariantsStatement
import Definitions.hex_9a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantMapsAffineOpenSmoothModelStatement
import Definitions.hex_16.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleMapsModPowMaximalIdealBaseStatement
import Definitions.hex_78.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothAwayOfQuotientPowEquivStatement
import Definitions.hex_18.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoBaseChangeOverBasicOpenOfTensorBijectiveStatement
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


