-- Prove2me | Definitions.hex_13.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPrimeRowTypeTopRestrictionMulLevelCharEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPrimeRowTypeTopRestrictionMulLevelCharEqOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T15:57:38.922299+00:00
-- url     : https://prove2.me/theorems/131f34df-b2e4-5e53-b7d8-308d3f0670e3
-- title:
--   Twist Prime Row Type Top Restriction Mul Level Char Eq One
-- statement:
--   Definitions and structural lemmas for Twist Prime Row Type Top Restriction Mul Level Char Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistPrimeRowTypeTopRestrictionMulLevelCharEqOne.lean

import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TopRowsQ
open GlobalTheory.TopStep GlobalTheory.Mem.Col2 GlobalTheory.TopLaw
end GlobalTheory.TopRowsQ


