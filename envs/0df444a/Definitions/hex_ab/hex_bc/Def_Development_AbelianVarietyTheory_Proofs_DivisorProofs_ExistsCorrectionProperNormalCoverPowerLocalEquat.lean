-- Prove2me | Definitions.hex_ab.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCorrectionProperNormalCoverPowerLocalEquat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCorrectionProperNormalCoverPowerLocalEquat
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:49:04.801207+00:00
-- url     : https://prove2.me/theorems/abbce202-424c-5163-b6c4-d0fcca1ea644
-- title:
--   Exists Correction Proper Normal Cover Power Local Equat
-- statement:
--   Definitions and structural lemmas for Exists Correction Proper Normal Cover Power Local Equat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCorrectionProperNormalCoverPowerLocalEquat.lean

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_69.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCorrectionApproximateIdealSectionsStatement
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorArcBlowup
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkElementsApproxLeadingTermQuotients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
namespace GlobalTheory.CorrCover
end GlobalTheory.CorrCover


