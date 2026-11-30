-- Prove2me | Definitions.hex_c0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantFrameRank
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantFrameRank
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:28:35.303782+00:00
-- url     : https://prove2.me/theorems/c04445ca-011f-4f19-aa97-890f0ef8fd57
-- title:
--   Dvr Determinant Frame Rank
-- statement:
--   Definitions and structural lemmas for Dvr Determinant Frame Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrDeterminantFrameRank.lean

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrdersStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspacesStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
namespace GlobalTheory.DetInv
section SlopeTestRemainingChoices
variable {O : Type} [CommRing O] {C : Type} [Field C] [Algebra O C]
end SlopeTestRemainingChoices
section Parts
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {C : Type} [Field C] [Algebra O C]
  {ε : PreTilt O p} {h : ℕ} {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ]
end Parts
end GlobalTheory.DetInv


