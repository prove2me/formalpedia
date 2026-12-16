-- Prove2me | Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSpectrumDualNumber
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSpectrumDualNumber
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:43:38.772398+00:00
-- url     : https://prove2.me/theorems/352e2f56-1ef7-5632-aca9-899cd1e1222a
-- title:
--   Subsingleton Spectrum Dual Number
-- statement:
--   Definitions and structural lemmas for Subsingleton Spectrum Dual Number, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonSpectrumDualNumber.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_5e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLineBundleFamilyCalculusRulesStatement
import Definitions.hex_51.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberFieldHomFlatSurjectiveStatement
import Definitions.hex_56.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftMonoOfFpqcCoverLiftStatement
import Definitions.hex_c6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonoFiniteTypeAgreementLocusInjectiveFamilStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.DualOpen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.DualOpen
end GlobalTheory.DualOpen


