-- Prove2me | Definitions.hex_f7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NcardSublatticesOfIndexPrimePowerLe
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NcardSublatticesOfIndexPrimePowerLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:24:29.605948+00:00
-- url     : https://prove2.me/theorems/f721cea9-f5f5-5471-9d88-e19d7deed930
-- title:
--   Ncard Sublattices Of Index Prime Power Le
-- statement:
--   Definitions and structural lemmas for Ncard Sublattices Of Index Prime Power Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NcardSublatticesOfIndexPrimePowerLe.lean

import Mathlib
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_f8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOperatorAlternatingSeriesIdentityStatement
import Definitions.hex_d3.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementarySublatticesOfIndexDegreesQBinomialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatHecke
namespace GlobalTheory.SubIdxCount
noncomputable def hc (q : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | r + 1, n => ∑ k ∈ Finset.range (n + 1), hc q r k * q ^ (r * (n - k))
def polP (q r : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range r, (1 - Polynomial.C ((q : ℂ) ^ i) * Polynomial.X)
end GlobalTheory.SubIdxCount
namespace GlobalTheory.SubIdxCount
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K]
end GlobalTheory.SubIdxCount


