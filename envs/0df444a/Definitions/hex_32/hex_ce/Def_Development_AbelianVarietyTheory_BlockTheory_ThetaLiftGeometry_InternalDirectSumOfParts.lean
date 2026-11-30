-- Prove2me | Definitions.hex_32.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InternalDirectSumOfParts
-- name    : Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InternalDirectSumOfParts
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:39:44.551061+00:00
-- url     : https://prove2.me/theorems/32cedf3e-f64a-47ce-8f8b-40400994ec3a
-- title:
--   Internal Direct Sum Of Parts
-- statement:
--   Definitions and structural lemmas for Internal Direct Sum Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/InternalDirectSumOfParts.lean

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
open Formalism.BasicNotions
universe u v
def PartsSum (R : Ranks) {FT : Type u} (M : ℕ → Type v) [∀ j, AddCommGroup (M j)] [∀ j, Module ℂ (M j)]
    (part : ∀ j, FT → Submodule ℂ (M j)) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ R.m → iSupIndep (part j) ∧ ⨆ π, part j π = ⊤
def PartsSumIn (R : Ranks) {FT : Type u} (A : ℕ → Type v) [∀ j, AddCommGroup (A j)] [∀ j, Module ℂ (A j)]
    (M : ∀ j, Submodule ℂ (A j)) (part : ∀ j, FT → Submodule ℂ (A j)) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ R.m → iSupIndep (part j) ∧ ⨆ π, part j π = M j
end GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria


