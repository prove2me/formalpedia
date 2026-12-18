-- Prove2me | Definitions.hex_f7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtOfMinAt5
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtOfMinAt5
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T02:02:40.544488+00:00
-- url     : https://prove2.me/theorems/f703715e-e6bc-51a2-834b-a1e2b663c292
-- title:
--   Exists Ext Of Min At5
-- statement:
--   Definitions and structural lemmas for Exists Ext Of Min At5, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExtOfMinAt5.lean

import Mathlib
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFieldPointLiftFiniteSurjectiveMorphismStatement
import Definitions.hex_f3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalNormalDomainFiniteExtensionStatement
import Definitions.hex_84.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionGenericPointFractionMeetStatement
import Definitions.hex_c6.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMinimalCompactificationExtensionOfCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc
open ReciprocityTheory.AnForm.R
open scoped CategoryTheory.Obj
open GlobalTheory.SiegJoin
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.MinExt
end GlobalTheory.MinExt


