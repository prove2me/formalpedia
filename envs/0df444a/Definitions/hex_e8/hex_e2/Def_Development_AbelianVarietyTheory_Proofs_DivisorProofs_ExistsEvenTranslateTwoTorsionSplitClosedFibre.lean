-- Prove2me | Definitions.hex_e8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenTranslateTwoTorsionSplitClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenTranslateTwoTorsionSplitClosedFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:39:27.333355+00:00
-- url     : https://prove2.me/theorems/e8e229ba-4dd6-5369-a67a-c8ca2a8977ed
-- title:
--   Exists Even Translate Two Torsion Split Closed Fibre
-- statement:
--   Definitions and structural lemmas for Exists Even Translate Two Torsion Split Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenTranslateTwoTorsionSplitClosedFibre.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ec.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitClosed
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenTransl
import Definitions.hex_f9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoTranslateEvenCubicalBundleStatement
import Definitions.hex_53.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslateCubicalBundlePrincipalPolarisatioStatement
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


