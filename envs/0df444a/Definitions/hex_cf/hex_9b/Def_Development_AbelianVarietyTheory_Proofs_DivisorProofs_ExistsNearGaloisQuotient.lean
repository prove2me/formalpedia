-- Prove2me | Definitions.hex_cf.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNearGaloisQuotient
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNearGaloisQuotient
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:27:32.740758+00:00
-- url     : https://prove2.me/theorems/cf9b0034-e823-5b83-a0cd-2b5de2d7cf9e
-- title:
--   Exists Near Galois Quotient
-- statement:
--   Definitions and structural lemmas for Exists Near Galois Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNearGaloisQuotient.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_cb.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisInvariantNbhdClosedFibreStatement
import Definitions.hex_a6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisQuotientInvariantOpenStatement
import Definitions.hex_24.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisQuotientSmoothBaseChangeIsoClosedFibreStatement
import Definitions.hex_ef.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueLocalDescentsNearClosedFibreGaloisStatement
import Definitions.hex_4e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLawDescendsGaloisInvariantOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


