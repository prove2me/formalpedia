-- Prove2me | Definitions.hex_10.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOrIsEmptyGenericMemberLinearSystem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOrIsEmptyGenericMemberLinearSystem
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:14:14.406329+00:00
-- url     : https://prove2.me/theorems/10c937c2-1c79-5c2b-a2fa-75169abfc06c
-- title:
--   Is Integral Or Is Empty Generic Member Linear System
-- statement:
--   Definitions and structural lemmas for Is Integral Or Is Empty Generic Member Linear System, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOrIsEmptyGenericMemberLinearSystem.lean

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_72.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenVar
import Definitions.hex_8f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOrIsEmptySubschemeOfPrimeChartsStatement
import Definitions.hex_52.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineBaseChangeOverFieldExtensionStatement
import Definitions.hex_77.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromSpecComapEqBotEqGenericPointStatement
import Definitions.hex_54.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericMemberSectionNeZeroIsPrimeAffineChartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.GenericMember
open GlobalTheory.ThickeningDetermines (secIdeal)
open scoped TensorProduct
namespace GlobalTheory
end GlobalTheory


