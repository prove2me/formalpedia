-- Prove2me | Definitions.hex_aa.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSectionNonvanishingClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSectionNonvanishingClosedFibre
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:23:18.884152+00:00
-- url     : https://prove2.me/theorems/aaf625bc-566a-55ff-847d-0adc26c3e58c
-- title:
--   Exists Open Section Nonvanishing Closed Fibre
-- statement:
--   Definitions and structural lemmas for Exists Open Section Nonvanishing Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenSectionNonvanishingClosedFibre.lean

import Mathlib
import Definitions.hex_44.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarried
import Definitions.hex_d1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceFibreSemiAbelianFieldPoint
import Definitions.hex_8f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSpecializesSameFibreIsIntegralHom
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


