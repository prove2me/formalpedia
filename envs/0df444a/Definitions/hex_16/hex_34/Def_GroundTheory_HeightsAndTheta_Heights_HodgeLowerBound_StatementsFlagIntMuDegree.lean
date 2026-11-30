-- Prove2me | Definitions.hex_16.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuDegree
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuDegree
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:25:25.549162+00:00
-- url     : https://prove2.me/theorems/16349c2e-0b7c-48dd-9c4c-224ede3763a7
-- title:
--   Statements Flag Int Mu Degree
-- statement:
--   Definitions and structural lemmas for Statements Flag Int Mu Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsFlagIntMuDegree.lean

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
def FlagIntMuDegree.Statement : Prop :=
  ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ), j ≤ N → ∀ b : Ψ × Fin N →₀ ℕ,
    b.degree ≠ (rhoBlock Ψ N j).degree →
      flagInt Ψ N (muPoly Ψ N j ^ dimN Ψ N j * monomial b 1) = 0
example : (1 : ℕ) ≤ 2 ∧
    (Finsupp.single ((), (0 : Fin 2)) 1 : Unit × Fin 2 →₀ ℕ).degree ≠ (rhoBlock Unit 2 1).degree := by
  have hrho : rhoBlock Unit 2 1 = 0 := by
    ext ⟨u, i⟩
    fin_cases i <;> simp [rhoBlock]
  refine ⟨by norm_num, ?_⟩
  rw [hrho]
  simp
end GroundTheory.Heights₂.Heights.LowerBoundFree


