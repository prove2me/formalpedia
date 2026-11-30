-- Prove2me | Definitions.hex_67.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatWachLetterRingCompletionOfDenseSaturated
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatWachLetterRingCompletionOfDenseSaturated
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:11:38.656563+00:00
-- url     : https://prove2.me/theorems/67a29ada-f76b-4bbb-8915-7414e11c05f5
-- title:
--   Flat Wach Letter Ring Completion Of Dense Saturated
-- statement:
--   Definitions and structural lemmas for Flat Wach Letter Ring Completion Of Dense Saturated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlatWachLetterRingCompletionOfDenseSaturated.lean

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
namespace GlobalTheory
namespace FlatCompl
section Level
variable {A R E : Type} [CommRing A] [CommRing R] [CommRing E] [Algebra A R] [Algebra A E]
  [Algebra R E] [IsScalarTower A R E]
variable (s : A) [IsLocalization.Away s R] (p : ℕ)
end Level
end FlatCompl
end GlobalTheory
namespace GlobalTheory
namespace FlatCompl
open AdicCompletion
end FlatCompl
end GlobalTheory
namespace GlobalTheory
end GlobalTheory


