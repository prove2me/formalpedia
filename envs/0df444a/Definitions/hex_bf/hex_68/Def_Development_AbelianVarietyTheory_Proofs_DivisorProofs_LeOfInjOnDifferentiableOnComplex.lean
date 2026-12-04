-- Prove2me | Definitions.hex_bf.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfInjOnDifferentiableOnComplex
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfInjOnDifferentiableOnComplex
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:39:45.985141+00:00
-- url     : https://prove2.me/theorems/bf685eb0-782e-5ad0-90de-f4cc843757a7
-- title:
--   Le Of Inj On Differentiable On Complex
-- statement:
--   Definitions and structural lemmas for Le Of Inj On Differentiable On Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeOfInjOnDifferentiableOnComplex.lean

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_79.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotInjOnOfFderivEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
namespace GlobalTheory.InjHol
def padZero (m n : ℕ) : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi fun i => if h : (i : ℕ) < m then LinearMap.proj ⟨i, h⟩ else 0
end GlobalTheory.InjHol


