-- Prove2me | Definitions.hex_2b.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_AutomorphicBallCount
-- name    : Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_AutomorphicBallCount
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:07:09.818056+00:00
-- url     : https://prove2.me/theorems/2bd8f090-a7d3-56cd-b7f5-f94657fa22bf
-- title:
--   Automorphic Ball Count
-- statement:
--   Definitions and structural lemmas for Automorphic Ball Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/AutomorphicBallCount.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.AutomorphicBallCount
open Formalism.MainNotions.S GlobalTheory.Count
def ballSet (I : AutInst) (x : I.GA) (r : InfinitePlace I.F → ℝ) : Set I.GA :=
  {γ | γ ∈ I.GFset ∧ (x⁻¹ * γ * x).2 ∈ I.Kset ∧ ∀ v, dHS (uMat ((x⁻¹ * γ * x).1 v)) ≤ r v}
def bigA (I : AutInst) (x : I.GA) : ℝ :=
  (3 * Real.sqrt (I.n : ℝ) / (tau1 I x) ^ 2) ^ (2 * (I.n ^ 2 * I.f))
def AutBallCount : Prop :=
  ∀ (I : AutInst), 1 ≤ I.n → ∀ (x : I.GA) (r : InfinitePlace I.F → ℝ), (∀ v, 0 ≤ r v) →
    (ballSet I x r).Finite ∧
      ((ballSet I x r).ncard : ℝ) ≤ bigA I x * Real.exp (2 * (I.n : ℝ) ^ 2 * ∑ v, r v)
end GlobalTheory.IndefiniteRowSideFullHecke.AutomorphicBallCount


