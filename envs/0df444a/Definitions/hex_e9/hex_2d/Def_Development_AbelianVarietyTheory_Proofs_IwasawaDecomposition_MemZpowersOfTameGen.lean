-- Prove2me | Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:55:04.482785+00:00
-- url     : https://prove2.me/theorems/e92d2407-0a29-56ec-949e-57c0849dcc7d
-- title:
--   Mem Zpowers Of Tame Gen
-- statement:
--   Definitions and structural lemmas for Mem Zpowers Of Tame Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemZpowersOfTameGen.lean

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace GlobalTheory.TameGenPowers
open scoped Pointwise
end GlobalTheory.TameGenPowers


