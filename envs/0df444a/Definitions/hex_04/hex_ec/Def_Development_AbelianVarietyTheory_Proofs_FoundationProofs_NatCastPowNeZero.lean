-- Prove2me | Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastPowNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastPowNeZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T18:34:59.200724+00:00
-- url     : https://prove2.me/theorems/04ece807-11bc-428b-913e-fa9b7aedbc73
-- title:
--   Nat Cast Pow Ne Zero
-- statement:
--   Definitions and structural lemmas for Nat Cast Pow Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatCastPowNeZero.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.LengthValuationTwists
namespace GlobalTheory.BlochKatoRank
section Bridge
open GlobalTheory.BlochKatoIntegralScalars
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O₀ : Type} [CommRing O₀] [Algebra ℤ_[l] O₀] [TopologicalSpace O₀]
  (Bw : LocBridge l E Ω Gw O₀) (P : LocPrime l) {m : ℕ}
end Bridge
end GlobalTheory.BlochKatoRank


