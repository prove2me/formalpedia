-- Prove2me | Definitions.hex_28.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstEqOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstEqOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:01:24.353418+00:00
-- url     : https://prove2.me/theorems/282d3fa6-3118-5273-8208-916bb2db7d55
-- title:
--   Const Eq One
-- statement:
--   Definitions and structural lemmas for Const Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstEqOne.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL ValuativeRel
namespace GlobalTheory.CompanionTheory.ExtCharU
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def dg {n : ℕ} (ϖ : kˣ) (e : Fin n → ℤ) : Fin n → kˣ := fun i => ϖ ^ e i
def rr (n : ℕ) : Fin n → ℤ := fun i => (n : ℤ) - 1 - (i : ℕ)
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
end GlobalTheory.CompanionTheory.ExtCharU


