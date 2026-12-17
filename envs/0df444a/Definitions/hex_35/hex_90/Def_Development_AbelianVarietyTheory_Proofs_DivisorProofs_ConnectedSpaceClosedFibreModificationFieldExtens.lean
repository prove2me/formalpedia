-- Prove2me | Definitions.hex_35.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedSpaceClosedFibreModificationFieldExtens
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedSpaceClosedFibreModificationFieldExtens
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:35:22.632048+00:00
-- url     : https://prove2.me/theorems/35905b48-50fc-5602-ae6a-23839f94efc2
-- title:
--   Connected Space Closed Fibre Modification Field Extens
-- statement:
--   Definitions and structural lemmas for Connected Space Closed Fibre Modification Field Extens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectedSpaceClosedFibreModificationFieldExtens.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_e0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppTopBijectiveAndSurjectiveNormalDomain
import Definitions.hex_6f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedSpaceClosedFibreFinitelyGeneratedExtStatement
import Definitions.hex_2b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreconnectedSpaceOfFinGenSubfieldBaseChangesStatement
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


