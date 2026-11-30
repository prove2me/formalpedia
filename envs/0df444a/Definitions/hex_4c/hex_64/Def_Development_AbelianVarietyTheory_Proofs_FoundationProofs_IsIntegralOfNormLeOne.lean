-- Prove2me | Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:19:02.83483+00:00
-- url     : https://prove2.me/theorems/4c64b655-00eb-55cc-b61a-7f0b49bb9e48
-- title:
--   Is Integral Of Norm Le One
-- statement:
--   Definitions and structural lemmas for Is Integral Of Norm Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralOfNormLeOne.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
namespace GlobalTheory.BlochKatoIntegralScalars
section Local
variable {l : ℕ} [Fact l.Prime]
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O₀ : Type} [CommRing O₀] [Algebra ℤ_[l] O₀] [TopologicalSpace O₀]
  (Bw : LocBridge l E Ω Gw O₀) (P : LocPrime l) {m : ℕ}
end Local
end GlobalTheory.BlochKatoIntegralScalars


