-- Prove2me | Definitions.hex_2f.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_GLCells
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_GLCells
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T17:42:07.311134+00:00
-- url     : https://prove2.me/theorems/2fd905c2-f439-523b-9f61-2ae84d3f74e7
-- title:
--   GLCells
-- statement:
--   Definitions and structural lemmas for GLCells, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalDoubleCosets/GLCells.lean

import Mathlib
import Definitions.hex_21.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_TracePow
import Definitions.hex_6d.hex_71.Def_GroundTheory_AutomorphicForms_GeometricLemmaFiltration
import Definitions.hex_18.hex_58.Def_GroundTheory_AutomorphicForms_WhittakerCells
import Theorems.hex_d0.hex_61.Thm_GroundTheory_Automorphic_permGL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.ConvolutionTheory.Loc Matrix
open GroundTheory.Automorphic (permGL permGL_apply)
open DoubleCoset (doubleCoset mem_doubleCoset)
namespace UpperTheory.Gal.LocD
section SlopeTestRemainingChoices
variable {E : Type} [Field E] {n : ℕ}
end SlopeTestRemainingChoices
end UpperTheory.Gal.LocD
end


