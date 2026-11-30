-- Prove2me | Definitions.hex_0a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormStepIntegrality
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormStepIntegrality
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:05:12.593526+00:00
-- url     : https://prove2.me/theorems/0a8bdebf-f6a6-5f79-8171-0c4e45b1ecfc
-- title:
--   Norm Step Integrality
-- statement:
--   Definitions and structural lemmas for Norm Step Integrality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormStepIntegrality.lean

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_83.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianNormLift
import Definitions.hex_ae.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitMulSubMemJacobsonOfFiniteResidueFielStatement
import Definitions.hex_6e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntegersHenselianFiniteResidueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.OrbFinAf
open scoped TensorProduct
namespace GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.OrbFinAf


