-- Prove2me | Definitions.hex_7b.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LocSec
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LocSec
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:28:44.899427+00:00
-- url     : https://prove2.me/theorems/7ba38bf2-5c55-5a58-b78c-f16cb091097b
-- title:
--   Loc Sec
-- statement:
--   Definitions and structural lemmas for Loc Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/LocSec.lean

import Definitions.hex_51.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolLeadHol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def zOfE (x : M2 n) : Matrix (Fin n) (Fin n) ℂ := (Complex.I • x.toBlocks₁₁ + x.toBlocks₁₂) * (u1 x)⁻¹
def LocSec : Prop :=
  ∀ (n : ℕ) (Z₀ : Matrix (Fin n) (Fin n) ℂ), ((-(Complex.I / 2)) • (Z₀ - Z₀ᴴ)).PosDef →
    ∃ s : Matrix (Fin n) (Fin n) ℂ → M2 n, (∀ᶠ Z in 𝓝 Z₀, InG (s Z) ∧ (s Z).det ≠ 0 ∧ zOfE (s Z) = Z) ∧
      ContDiffAt ℝ 1 s Z₀
def Fib : Prop :=
  ∀ (n : ℕ) (y y' : GR n), zOfE (mR y) = zOfE (mR y') → InK (mR (y⁻¹ * y'))
end PositivityTheory.Rg.Sw.HSt


