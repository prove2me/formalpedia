-- Prove2me | Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NTorsionRationalCanonicalFamilyDividedData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NTorsionRationalCanonicalFamilyDividedData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:38:13.196485+00:00
-- url     : https://prove2.me/theorems/508bb1fe-1753-50ff-94a9-b96982b25735
-- title:
--   NTorsion Rational Canonical Family Divided Data
-- statement:
--   Definitions and structural lemmas for NTorsion Rational Canonical Family Divided Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NTorsionRationalCanonicalFamilyDividedData.lean

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_71.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionRationalOfRetractGaloisFixedPointsStatement
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionGaloisFixedCanonicalNDividedFamilyStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


