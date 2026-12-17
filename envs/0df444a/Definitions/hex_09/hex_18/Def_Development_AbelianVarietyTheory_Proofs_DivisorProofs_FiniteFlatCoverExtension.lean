-- Prove2me | Definitions.hex_09.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatCoverExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatCoverExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:32:59.060138+00:00
-- url     : https://prove2.me/theorems/09189e84-3268-5bff-b346-98a89264d210
-- title:
--   Finite Flat Cover Extension
-- statement:
--   Definitions and structural lemmas for Finite Flat Cover Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFlatCoverExtension.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportPullbackEqPreimageStatement
import Definitions.hex_8d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleLengthDisjointSupportStatement
import Definitions.hex_27.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatQuasicoherentLocalStatement
import Definitions.hex_e8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatAffineAvoidingStatement
import Definitions.hex_d6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMapClosedFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Twist
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ProjBase
end GlobalTheory.ProjBase


