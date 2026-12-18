-- Prove2me | Definitions.hex_3c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCorrectionProperNormalCoverPowerLocalEquatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCorrectionProperNormalCoverPowerLocalEquatStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T01:13:41.305243+00:00
-- url     : https://prove2.me/theorems/3c1857f2-1b88-5f85-9b0b-20e903cf8ce3
-- title:
--   Exists Correction Proper Normal Cover Power Local Equat Statement
-- statement:
--   Definitions and structural lemmas for Exists Correction Proper Normal Cover Power Local Equat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCorrectionProperNormalCoverPowerLocalEquatStatement.lean

import Mathlib
import Definitions.hex_ab.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCorrectionProperNormalCoverPowerLocalEquat
import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_69.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCorrectionApproximateIdealSectionsStatement
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorArcBlowup
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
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


