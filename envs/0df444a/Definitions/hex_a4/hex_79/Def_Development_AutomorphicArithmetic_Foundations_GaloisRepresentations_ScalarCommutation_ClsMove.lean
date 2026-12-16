-- Prove2me | Definitions.hex_a4.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ClsMove
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ClsMove
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:22:34.33721+00:00
-- url     : https://prove2.me/theorems/a4796e8c-961a-524a-b5ab-f3d2f60f3f05
-- title:
--   Cls Move
-- statement:
--   Definitions and structural lemmas for Cls Move, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/ClsMove.lean

import Mathlib
import Definitions.hex_9a.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_TypeSlice
import Definitions.hex_76.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DformRelEquivalence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Polynomial GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCx GlobalTheory.LKDef
open UpperTheory.Gal.LocalSmoothExtension
open scoped TensorProduct Classical
namespace UpperTheory.Gal.Spc
section Ring
variable {S A : Type*} [Ring S] [CommRing A] [Algebra A S]
end Ring
variable {p : ℕ} [Fact p.Prime]
end UpperTheory.Gal.Spc


