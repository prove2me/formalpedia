-- Prove2me | Definitions.hex_ca.hex_05.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLCupRel
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLCupRel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:23:56.19691+00:00
-- url     : https://prove2.me/theorems/ca053bb5-d12d-5855-9a16-e01e77a4a805
-- title:
--   PLCup Rel
-- statement:
--   Definitions and structural lemmas for PLCup Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PLCupRel.lean

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_f0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeltaCupProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct
section
variable {β κ : Type} [LinearOrder β] [LinearOrder κ]
def ext0 {X : Type} [Zero X] (x : Finset β → X) : Finset (β ⊕ₗ κ) → X :=
  fun s => if rgt s = ∅ then x (lft s) else 0
end
section
variable {β κ : Type} [LinearOrder β] [LinearOrder κ]
variable {E E' E'' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
  [AddCommGroup E''] [Module ℂ E''] (μ : E →ₗ[ℂ] E' →ₗ[ℂ] E'')
end


