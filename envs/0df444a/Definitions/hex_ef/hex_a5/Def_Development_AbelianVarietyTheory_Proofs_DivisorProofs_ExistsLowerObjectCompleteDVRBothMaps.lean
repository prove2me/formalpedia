-- Prove2me | Definitions.hex_ef.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerObjectCompleteDVRBothMaps
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerObjectCompleteDVRBothMaps
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:56:10.028545+00:00
-- url     : https://prove2.me/theorems/efa5c1e5-01e6-51a1-90c9-dfb07952ab8f
-- title:
--   Exists Lower Object Complete DVRBoth Maps
-- statement:
--   Definitions and structural lemmas for Exists Lower Object Complete DVRBoth Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerObjectCompleteDVRBothMaps.lean

import Mathlib
import Definitions.hex_05.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodGens
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_81.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompBEq
import Definitions.hex_45.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnTorusComp
import Definitions.hex_25.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyLatticeIdentificationEqIdStatement
import Definitions.hex_78.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBaseEqOfMatchingPullbacksStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


