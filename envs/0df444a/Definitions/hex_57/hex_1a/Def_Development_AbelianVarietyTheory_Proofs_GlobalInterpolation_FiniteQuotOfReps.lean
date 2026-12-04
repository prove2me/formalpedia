-- Prove2me | Definitions.hex_57.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuotOfReps
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuotOfReps
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:16:10.943867+00:00
-- url     : https://prove2.me/theorems/571a6e6d-e2e0-5745-a983-cccfad9d9984
-- title:
--   Finite Quot Of Reps
-- statement:
--   Definitions and structural lemmas for Finite Quot Of Reps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteQuotOfReps.lean

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.ChainTheta
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
section Fin
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {a b : ℕ}
def homG (N : Submodule (𝓞 E) (Sp E a)) (N' : Submodule (𝓞 E) (Sp E b)) : Submodule (𝓞 E) (HomE E a b) where
  carrier := {x | ∀ y ∈ N, x y ∈ N'}
  add_mem' := fun hx hx' y hy => add_mem (hx y hy) (hx' y hy)
  zero_mem' := fun _ _ => zero_mem _
  smul_mem' := fun r _ hx y hy => Submodule.smul_mem _ r (hx y hy)
end Fin
end GlobalTheory.ChainTheta


