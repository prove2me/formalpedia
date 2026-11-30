-- Prove2me | Definitions.hex_6a.hex_dd.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSingletonTensorGenMul
-- name    : Development_EtaleCohomology_TateTwists_EtaleTateTwistSingletonTensorGenMul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:12:22.055002+00:00
-- url     : https://prove2.me/theorems/6add7393-e4c7-5e61-8f72-1659f8312a75
-- title:
--   Etale Tate Twist Singleton Tensor Gen Mul
-- statement:
--   Definitions and structural lemmas for Etale Tate Twist Singleton Tensor Gen Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistSingletonTensorGenMul.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
def LateralTheory.EtaleFoundations.EtaleTateTwistSingletonTensorGenMul : Prop :=
  ∀ (q : ℕ) [NeZero q] (i j k : ℤ), i + j = k → ∃ μ : Pair (sgl (tw q i)) (sgl (tw q j)) (sgl (tw q k)), μ.IsTensor ∧ ∀ (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)), μ.mul U 0 0 0 (add_zero 0) (Sec.map (sglι _) (twGen i ζ)) (Sec.map (sglι _) (twGen j ζ)) = Sec.map (sglι _) (twGen k ζ)


