-- Prove2me | Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T13:30:39.424828+00:00
-- url     : https://prove2.me/theorems/b48f550b-7742-51d7-ad5a-1ebc23df4481
-- title:
--   Exists Tensor Finite Adele Equiv
-- statement:
--   Definitions and structural lemmas for Exists Tensor Finite Adele Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsTensorFiniteAdeleEquiv.lean

import Mathlib
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding Complex Classical
open scoped TensorProduct ContDiff nonZeroDivisors
namespace GlobalTheory.AdeleBaseChange
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.DIV Formalism.UG Formalism.UG.P
end GlobalTheory.AdeleBaseChange


