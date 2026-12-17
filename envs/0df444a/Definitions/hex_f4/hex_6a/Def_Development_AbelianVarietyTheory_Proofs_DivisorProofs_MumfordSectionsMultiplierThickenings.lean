-- Prove2me | Definitions.hex_f4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordSectionsMultiplierThickenings
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordSectionsMultiplierThickenings
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:28:40.674874+00:00
-- url     : https://prove2.me/theorems/f46a2d4f-6a25-52fb-ae7f-2b06db815df3
-- title:
--   Mumford Sections Multiplier Thickenings
-- statement:
--   Definitions and structural lemmas for Mumford Sections Multiplier Thickenings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordSectionsMultiplierThickenings.lean

import Mathlib
import Definitions.hex_c0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSameExpansionThickeningOpenStatement
import Definitions.hex_0d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordMultiplierThickeningChartSectionsStatement
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartExpOn
import Definitions.hex_b9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExpandsAtSectionUniformisedStatement
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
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
namespace GlobalTheory.MumMult
end GlobalTheory.MumMult


