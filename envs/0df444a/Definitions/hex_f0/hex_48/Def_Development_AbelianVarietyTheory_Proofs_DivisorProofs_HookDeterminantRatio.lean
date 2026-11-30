-- Prove2me | Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatio
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatio
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:11:41.325919+00:00
-- url     : https://prove2.me/theorems/f048d7de-61a2-49ea-8d6c-55d99dcaee1d
-- title:
--   Hook Determinant Ratio
-- statement:
--   Definitions and structural lemmas for Hook Determinant Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookDeterminantRatio.lean

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
namespace GlobalTheory.HookSchur
def hs {R : Type} [CommRing R] (x : ℕ → R) (N : ℕ) : ℕ → ℕ → R :=
  Nat.rec (motive := fun _ => ℕ → ℕ → R)
    (fun a => Nat.rec (motive := fun _ => ℕ → R) (fun r => if r = 0 then 1 else 0)
      (fun _ _ _ => 0) a)
    (fun N prev a => Nat.rec (motive := fun _ => ℕ → R) (fun r => if r = 0 then 1 else 0)
      (fun a cur r => x N * cur r + prev (a + 1) r +
        (if r = 0 then 0 else x N * prev (a + 1) (r - 1))) a) N
section
variable {R : Type} [CommRing R] (x : ℕ → R)
def rem (N a : ℕ) (y : R) : R := ∑ r ∈ range N, (-1) ^ r * hs x N a r * y ^ (N - 1 - r)
end
end GlobalTheory.HookSchur


