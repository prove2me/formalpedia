-- Prove2me | Definitions.hex_f3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSectionsPullbackLeMulTwistDominantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSectionsPullbackLeMulTwistDominantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:35:07.735872+00:00
-- url     : https://prove2.me/theorems/f31d968e-ef12-5c61-bbd2-bf5cd265d0c4
-- title:
--   Finrank Sections Pullback Le Mul Twist Dominant Statement
-- statement:
--   Definitions and structural lemmas for Finrank Sections Pullback Le Mul Twist Dominant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankSectionsPullbackLeMulTwistDominantStatement.lean

import Mathlib
import Definitions.hex_0b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSectionsPullbackLeMulTwistDominant
import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_bf.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDivisorDominantPullbackWithClass
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier


