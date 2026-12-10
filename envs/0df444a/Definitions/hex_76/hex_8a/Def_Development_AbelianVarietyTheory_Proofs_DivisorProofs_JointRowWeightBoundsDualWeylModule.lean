-- Prove2me | Definitions.hex_76.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointRowWeightBoundsDualWeylModule
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointRowWeightBoundsDualWeylModule
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T10:05:49.800474+00:00
-- url     : https://prove2.me/theorems/768a7765-a2ed-5c40-8703-a5e7e8b631de
-- title:
--   Joint Row Weight Bounds Dual Weyl Module
-- statement:
--   Definitions and structural lemmas for Joint Row Weight Bounds Dual Weyl Module, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointRowWeightBoundsDualWeylModule.lean

import Mathlib
import Definitions.hex_76.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChange
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_1b.hex_0c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_BideterminantDominance
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
namespace GlobalTheory.HighWt
end GlobalTheory.HighWt
namespace GlobalTheory.HighWt
open MvPolynomial Formalism.GradedWeylDivisibility
end GlobalTheory.HighWt


