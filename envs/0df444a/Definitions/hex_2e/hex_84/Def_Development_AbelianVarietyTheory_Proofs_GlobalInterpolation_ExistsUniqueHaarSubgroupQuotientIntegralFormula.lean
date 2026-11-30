-- Prove2me | Definitions.hex_2e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueHaarSubgroupQuotientIntegralFormula
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueHaarSubgroupQuotientIntegralFormula
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:47:25.01081+00:00
-- url     : https://prove2.me/theorems/2e844b95-2e49-5d1e-89d8-6bb57b64d95c
-- title:
--   Exists Unique Haar Subgroup Quotient Integral Formula
-- statement:
--   Definitions and structural lemmas for Exists Unique Haar Subgroup Quotient Integral Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueHaarSubgroupQuotientIntegralFormula.lean

import Mathlib
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InvariantRadonFibre
import Definitions.hex_84.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueHaarOfInvariantRadonOnCosetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre
open scoped ENNReal NNReal
namespace GlobalTheory.Proof.existsUnique_haar_subgroup_quotient_integral_formula
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (H : Subgroup G)
end
end GlobalTheory.Proof.existsUnique_haar_subgroup_quotient_integral_formula


