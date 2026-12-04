-- Prove2me | Definitions.hex_1c.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CurveGR
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CurveGR
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:50:52.727054+00:00
-- url     : https://prove2.me/theorems/1caa032b-4b73-5a62-a046-f17dfa8ebc86
-- title:
--   Curve GR
-- statement:
--   Definitions and structural lemmas for Curve GR, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CurveGR.lean

import Definitions.hex_37.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_RcCongr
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
open scoped NNReal
namespace PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def dir1 (Z : M2 n) : M2 n := (1 / 2 : ℂ) • (Z + sig Z)
def dir2 (Z : M2 n) : M2 n := (1 / (2 * Complex.I)) • (Z - sig Z)
def CurveGR : Prop :=
  ∀ (n : ℕ) (Z : M2 n) (b : Bool), ∃ γ : ℝ → GR n, Continuous γ ∧ γ 0 = 1 ∧
    (∀ s t, γ (s + t) = γ s * γ t) ∧
    ∀ t, mR (γ t) = NormedSpace.exp ((t : ℂ) • (if b then dir1 Z else dir2 Z))
def FzDer : Prop :=
  ∀ (n m : ℕ) (e : ℤ) (w : ℂ) (Z : M2 n) (b : Bool), ∃ C : ℝ, 0 ≤ C ∧ ∀ y : GR n,
    ∃ R : ℂ, HasDerivAt (fun s : ℝ => fz m e w (mR y * NormedSpace.exp ((s : ℂ) • (if b then dir1 Z else dir2 Z)))) R 0 ∧
      ‖R‖ ≤ C * ‖fz m e w (mR y)‖
end PositivityTheory.Rg.Sw.HSt


