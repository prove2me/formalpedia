-- Prove2me | Definitions.hex_ff.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualJumpRangeNegativeSignPlaceProof
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualJumpRangeNegativeSignPlaceProof
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:20:29.601674+00:00
-- url     : https://prove2.me/theorems/ff2e3640-77c5-52b2-bc1a-7e9ec58919a7
-- title:
--   Dual Jump Range Negative Sign Place Proof
-- statement:
--   Definitions and structural lemmas for Dual Jump Range Negative Sign Place Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualJumpRangeNegativeSignPlaceProof.lean

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_db.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDual1Dot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Pass.JumpDualStep
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Polynomial TensorProduct
open Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.CongruenceModules
end GlobalTheory.Pass.JumpDualStep


