-- Prove2me | Definitions.hex_d8.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightMemCone
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightMemCone
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:20:38.995935+00:00
-- url     : https://prove2.me/theorems/d8b40ef2-3328-5baa-b6d6-3a75c355a0f2
-- title:
--   Highest Weight Mem Cone
-- statement:
--   Definitions and structural lemmas for Highest Weight Mem Cone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestWeightMemCone.lean

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.HighestCone
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {K : Fin n → Fin n → Module.End ℂ V}
def shift (c : Fin n → Fin n → ℕ) (t : Fin n) : ℝ :=
  ∑ a, ∑ b, (c a b : ℝ) * ((if t = a then 1 else 0) - (if t = b then 1 else 0))
def coneSpan (K : Fin n → Fin n → Module.End ℂ V) (lev : Fin n → ℕ) (ν : Fin n → ℝ) :
    Submodule ℂ V :=
  Submodule.span ℂ {y | ∃ c : Fin n → Fin n → ℕ, (∀ a b, c a b ≠ 0 → lev b < lev a) ∧
    ∀ t, K t t y = (((ν t + shift c t : ℝ)) : ℂ) • y}
end GlobalTheory.CompanionTheory.HighestCone


