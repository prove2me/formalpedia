-- Prove2me | Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T17:36:50.785646+00:00
-- url     : https://prove2.me/theorems/479c6d66-af22-5c70-8744-c7576a4649f7
-- title:
--   Exists Place Emb
-- statement:
--   Definitions and structural lemmas for Exists Place Emb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceEmb.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.LengthValuationTwists
namespace GlobalTheory.EmbThroughCompletion
section Norm
variable {E C : Type} [Field E] [NumberField E] [NormedField C] [IsUltrametricDist C]
end Norm
section Padic
variable {l : ℕ} [Fact l.Prime]
variable {E : Type} [Field E] [NumberField E]
variable {Ω : Type} [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O)
end Padic
end GlobalTheory.EmbThroughCompletion


