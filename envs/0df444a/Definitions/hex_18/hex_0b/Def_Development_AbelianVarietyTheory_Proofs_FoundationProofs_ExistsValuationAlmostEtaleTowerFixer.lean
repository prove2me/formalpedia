-- Prove2me | Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationAlmostEtaleTowerFixer
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationAlmostEtaleTowerFixer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T17:37:46.641055+00:00
-- url     : https://prove2.me/theorems/180b94fe-de05-5f9d-b763-06a3095dc271
-- title:
--   Exists Valuation Almost Etale Tower Fixer
-- statement:
--   Definitions and structural lemmas for Exists Valuation Almost Etale Tower Fixer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationAlmostEtaleTowerFixer.lean

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalFiniteIndexFixingStatement
import Definitions.hex_13.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostPurityOfNormalFiniteIndexSubgroupStatement
import Definitions.hex_bd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxPthRootFixedFieldCyclotomicTowerStatement
import Definitions.hex_8d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
namespace GlobalTheory.ValuationAlmostSeparation
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
end GlobalTheory.ValuationAlmostSeparation
open GlobalTheory.ValuationAlmostSeparation


