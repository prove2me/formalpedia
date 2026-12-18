-- Prove2me | Definitions.hex_3b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFormsTransversalAtComplexPoints
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFormsTransversalAtComplexPoints
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T01:50:43.56438+00:00
-- url     : https://prove2.me/theorems/3bab3fc4-e265-57c6-a223-5e9ae340244a
-- title:
--   Exists Forms Transversal At Complex Points
-- statement:
--   Definitions and structural lemmas for Exists Forms Transversal At Complex Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFormsTransversalAtComplexPoints.lean

import Mathlib
import Definitions.hex_33.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FRatioSelf
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_90.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFormsVanishingComplexPointsFullJetsStatement
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraicSardShiftedFunctionsRegularZerosStatement
import Definitions.hex_cb.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteComplexPointsTransversalZerosStatement
import Definitions.hex_d7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqTopOfForallComplexPointsMemOpensStatement
import Definitions.hex_fd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RatioSpanCotangentChangeDenominatorStatement
import Definitions.hex_d1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsProjFormNonvanishingGenericPointComplexPoiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.EtProj.Transv
open GlobalTheory.ProjSpace GlobalTheory.ProjFrac
end GlobalTheory.EtProj.Transv
namespace GlobalTheory.EtProj.Transv
open GlobalTheory.ProjSpace
end GlobalTheory.EtProj.Transv
namespace GlobalTheory.EtProj.Transv
open GlobalTheory.ProjSpace
end GlobalTheory.EtProj.Transv


