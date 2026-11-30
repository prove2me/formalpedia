-- Prove2me | Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularAdjoinRoots
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularAdjoinRoots
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:02.98321+00:00
-- url     : https://prove2.me/theorems/fd2009fc-137c-424f-a37c-9c4d805873c7
-- title:
--   Is Regular Adjoin Roots
-- statement:
--   Definitions and structural lemmas for Is Regular Adjoin Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularAdjoinRoots.lean

import Mathlib
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open MvPolynomial
namespace GlobalTheory.RootAdjoin
variable {R : Type} [CommRing R] {r : ℕ} (n : ℕ) (x : Fin r → R)
noncomputable abbrev rel : Ideal (MvPolynomial (Fin r) R) :=
  Ideal.span (Set.range fun i => X i ^ n - C (x i))
noncomputable def wt (a : Fin r →₀ ℕ) : R := by
  classical exact if ∀ i, n ∣ a i then ∏ i, x i ^ (a i / n) else 0
noncomputable def lin : MvPolynomial (Fin r) R →ₗ[R] R :=
  (basisMonomials (Fin r) R).constr R (wt n x)
end GlobalTheory.RootAdjoin


