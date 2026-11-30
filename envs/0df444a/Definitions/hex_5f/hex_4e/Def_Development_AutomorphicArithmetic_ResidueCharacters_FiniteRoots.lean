-- Prove2me | Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
-- name    : Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:12:26.676683+00:00
-- url     : https://prove2.me/theorems/5f4eb8f1-7894-4641-a055-169dc4d32084
-- title:
--   Finite Roots
-- statement:
--   Definitions and structural lemmas for Finite Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/FiniteRoots.lean

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
namespace UpperTheory.N.Cyc
variable {l : ℕ} [Fact l.Prime]
theorem finite_roots {M : ℕ} (hM : 0 < M) : {x : Om l | x ^ M = 1}.Finite := by
  classical
  refine (Polynomial.nthRoots M (1 : Om l)).toFinset.finite_toSet.subset fun x hx => ?_
  simpa [Polynomial.mem_nthRoots hM] using hx
def Kc (l : ℕ) [Fact l.Prime] (M : ℕ) (hM : 0 < M) : FinExt l :=
  ⟨IntermediateField.adjoin ℚ_[l] {x : Om l | x ^ M = 1}, by
    haveI := (finite_roots (l := l) hM).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x⟩
theorem lcm_pos {N : ℕ} (hN : 0 < N) : 0 < Nat.lcm l N := Nat.lcm_pos (Fact.out : l.Prime).pos hN
end UpperTheory.N.Cyc
end


