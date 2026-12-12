-- Prove2me | Definitions.hex_55.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSpanVanishingEqUniformiserMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSpanVanishingEqUniformiserMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:13:53.911374+00:00
-- url     : https://prove2.me/theorems/55c83cbf-bcd0-5b79-974a-8a7db4c59ea4
-- title:
--   Theta Span Vanishing Eq Uniformiser Mul
-- statement:
--   Definitions and structural lemmas for Theta Span Vanishing Eq Uniformiser Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSpanVanishingEqUniformiserMul.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_ae.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeSendsClosedFibreGenericPointDvrStatement
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularAtPointFunctionFieldMapOfGenericPointCompStatement
import Definitions.hex_2a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDvrClosedFibreStalkUniformiserStatement
import Definitions.hex_91.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldLinearIndependentClosedFibreGenericPStatement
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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
namespace GlobalTheory.Desc.ModPi
end GlobalTheory.Desc.ModPi


