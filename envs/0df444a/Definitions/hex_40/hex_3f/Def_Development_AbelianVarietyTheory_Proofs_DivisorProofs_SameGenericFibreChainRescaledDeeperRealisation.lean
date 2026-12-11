-- Prove2me | Definitions.hex_40.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameGenericFibreChainRescaledDeeperRealisation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameGenericFibreChainRescaledDeeperRealisation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:45:25.965656+00:00
-- url     : https://prove2.me/theorems/403fd0d9-ac8c-50e0-b8d8-2f068d2e93d0
-- title:
--   Same Generic Fibre Chain Rescaled Deeper Realisation
-- statement:
--   Definitions and structural lemmas for Same Generic Fibre Chain Rescaled Deeper Realisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SameGenericFibreChainRescaledDeeperRealisation.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Poinc.SameChain
end GlobalTheory.Poinc.SameChain


