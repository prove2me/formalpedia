-- Prove2me | Definitions.hex_2e.hex_36.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BrEqv
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_BrEqv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:49:40.312153+00:00
-- url     : https://prove2.me/theorems/2e362d27-69bc-50ce-9aaa-7db5d45dd195
-- title:
--   Br Eqv
-- statement:
--   Definitions and structural lemmas for Br Eqv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/BrEqv.lean

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.Forms GlobalTheory.BranchFormula
namespace GlobalTheory.KJInf
variable {ι : Type} [Fintype ι] {N n : ℕ}
def BrEqv (hN : N = n + 1) (G : ι → Matrix (Fin N) (Fin N) ℂ) (G' : ι → Matrix (Fin n) (Fin n) ℂ) (lam : ι → DomWeight N)
    (sg : ι → DomWeight n) (T : (Frames G → ℂ) →ₗ[ℂ] (Frames G' → ℂ)) : Prop :=
  (∀ Φ ∈ ValC G lam, T Φ ∈ ValC G' sg) ∧
    ∀ (k : ι → Matrix (Fin n) (Fin n) ℂ) (kt : ι → Matrix (Fin N) (Fin N) ℂ), IsUni k → (∀ τ, IsBlock hN (kt τ) (k τ) 1) →
      ∀ Φ ∈ ValC G lam, ∀ Φ' : Frames G → ℂ, (∀ y y', IsTr kt y y' → Φ' y = Φ y') →
        ∀ z z', IsTr k z z' → T Φ' z = T Φ z'
example (hN : N = n + 1) (G : ι → Matrix (Fin N) (Fin N) ℂ) (G' : ι → Matrix (Fin n) (Fin n) ℂ) (lam : ι → DomWeight N)
    (sg : ι → DomWeight n) : BrEqv hN G G' lam sg 0 :=
  ⟨fun _ _ => Submodule.zero_mem _, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
end GlobalTheory.KJInf
end


