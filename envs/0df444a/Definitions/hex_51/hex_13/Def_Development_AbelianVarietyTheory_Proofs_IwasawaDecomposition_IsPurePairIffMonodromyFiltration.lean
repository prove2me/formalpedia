-- Prove2me | Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:02:43.464958+00:00
-- url     : https://prove2.me/theorems/5113cba0-b59b-4c71-9f74-a401b6a30469
-- title:
--   Is Pure Pair Iff Monodromy Filtration
-- statement:
--   Definitions and structural lemmas for Is Pure Pair Iff Monodromy Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPurePairIffMonodromyFiltration.lean

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module GlobalTheory.WeilDeligne
namespace GlobalTheory.WeilDeligne
section Graded
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {U : ℤ → Submodule K V}
  {N : End K V}
end Graded
end GlobalTheory.WeilDeligne


