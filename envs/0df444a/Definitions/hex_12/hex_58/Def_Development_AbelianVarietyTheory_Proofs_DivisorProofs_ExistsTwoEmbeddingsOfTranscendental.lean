-- Prove2me | Definitions.hex_12.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoEmbeddingsOfTranscendental
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoEmbeddingsOfTranscendental
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T00:21:53.179707+00:00
-- url     : https://prove2.me/theorems/1258baed-9bc9-5634-b5a9-5219fd2ddff0
-- title:
--   Exists Two Embeddings Of Transcendental
-- statement:
--   Definitions and structural lemmas for Exists Two Embeddings Of Transcendental, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwoEmbeddingsOfTranscendental.lean

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_95.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimensionOfDominantFlatCover
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.CovTop
namespace GlobalTheory.ProjDrop
noncomputable def deg {A B : Type} [Field A] [Field B] (f : A →+* B) : ℕ :=
  @Module.finrank A B _ _ f.toAlgebra.toModule
end GlobalTheory.ProjDrop


