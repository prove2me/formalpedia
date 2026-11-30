-- Prove2me | Definitions.hex_3c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionTwistDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionTwistDecomposition
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:23:54.832151+00:00
-- url     : https://prove2.me/theorems/3c48f5cb-87ba-5daa-94e4-12f878eff4a9
-- title:
--   Theta Section Twist Decomposition
-- statement:
--   Definitions and structural lemmas for Theta Section Twist Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSectionTwistDecomposition.lean

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
namespace GlobalTheory.CoverDecomp
end GlobalTheory.CoverDecomp


