-- Prove2me | Definitions.hex_99.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNearPointOfEtaleOnFibreSmooth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNearPointOfEtaleOnFibreSmooth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:42:18.525838+00:00
-- url     : https://prove2.me/theorems/99ee8206-ad6b-5cba-af6c-a69a07b9fbec
-- title:
--   Etale Near Point Of Etale On Fibre Smooth
-- statement:
--   Definitions and structural lemmas for Etale Near Point Of Etale On Fibre Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNearPointOfEtaleOnFibreSmooth.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_4c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleAwayOfBijectiveMapBaseChangeStatement
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationTensorPrimeComapCompatStatement
import Definitions.hex_aa.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreEtaleRestrictOpenStatement
import Definitions.hex_62.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalisationOfEtaleAffineFibreStatement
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


