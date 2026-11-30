-- Prove2me | Definitions.hex_35.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFinitelyGeneratedSerreClass
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFinitelyGeneratedSerreClass
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:32:20.952006+00:00
-- url     : https://prove2.me/theorems/3562274b-5d5c-41e8-96c1-3270092f2325
-- title:
--   Almost Finitely Generated Serre Class
-- statement:
--   Definitions and structural lemmas for Almost Finitely Generated Serre Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFinitelyGeneratedSerreClass.lean

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.AlmostFinite
section Sub
variable {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
def AF (c : R) (N : Submodule R M) : Prop :=
  ∃ (n : ℕ) (G : Submodule R M), G.FG ∧ G ≤ N ∧ ∀ x ∈ N, c ^ n • x ∈ G
def AN (c : R) (A : Submodule R M) : Prop := ∀ N : Submodule R M, N ≤ A → AF c N
end Sub
end GlobalTheory.CompanionTheory.AlmostFinite


