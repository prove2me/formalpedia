-- Prove2me | Definitions.hex_d0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFieldPointLiftFiniteSurjectiveMorphism
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFieldPointLiftFiniteSurjectiveMorphism
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:15:09.061485+00:00
-- url     : https://prove2.me/theorems/d00725aa-39fe-5c13-b57d-8243e98b2ead
-- title:
--   Exists Field Point Lift Finite Surjective Morphism
-- statement:
--   Definitions and structural lemmas for Exists Field Point Lift Finite Surjective Morphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFieldPointLiftFiniteSurjectiveMorphism.lean

import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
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
namespace GlobalTheory.FinLift
end GlobalTheory.FinLift


