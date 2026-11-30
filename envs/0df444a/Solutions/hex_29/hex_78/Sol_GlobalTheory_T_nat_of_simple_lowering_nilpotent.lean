-- Prove2me | solution 1 for GlobalTheory.T.nat_of_simple_lowering_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:02:01.154647+00:00
-- url     : https://prove2.me/submissions/5df43092-af43-4f2c-9402-77d5a7b86916

import Mathlib
import Definitions.hex_7c.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatOfSimpleLoweringNilpotent
import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_31.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatOfSimpleLoweringNilpotentStatement
import Theorems.hex_46.hex_ec.Thm_GlobalTheory_CompanionTheory_PresRho_natural_of_primitive


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (μ : Fin n → ℤ) (x : U n) (i j : Fin n), IsAdW μ x → (∀ a : Fin n × Fin n, IsUpper a → e a * x ∈ Jp n) → x ∉ Jp n → (j : ℕ) = i + 1 → (∃ N : ℕ, e (j, i) ^ N * x ∈ Jp n) → ∃ p : ℕ, 1 + μ i - μ j = (p : ℤ) := by
  first | exact @GlobalTheory.CompanionTheory.PresRho.natural_of_primitive | exact GlobalTheory.CompanionTheory.PresRho.natural_of_primitive | (intros; apply GlobalTheory.CompanionTheory.PresRho.natural_of_primitive <;> assumption)
end _root_.GlobalTheory.T
