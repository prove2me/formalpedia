-- Prove2me | Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:20:11.666545+00:00
-- url     : https://prove2.me/theorems/a89e351c-34cf-4fa3-9265-ca97f13e8cb6
-- title:
--   PSegre Closure Number
-- statement:
--   Definitions and structural lemmas for PSegre Closure Number, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
section Hsymm
def flagVar (N n k : ℕ) : MvPolynomial (Fin (N + n)) ℤ :=
  if h : k < N then X (Fin.castAdd n ⟨k, h⟩) else 0
def flagHsymm (N n : ℕ) : ℕ → ℕ → MvPolynomial (Fin (N + n)) ℤ
  | 0, c => if c = 0 then 1 else 0
  | k + 1, c => ∑ j ∈ Finset.range (c + 1), flagHsymm N n k (c - j) * flagVar N n k ^ j
end Hsymm
section PairNum
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)]
  {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end PairNum
end
end GroundTheory.Heights₂.Heights.NumbersDVR


